#!/usr/bin/env python3
"""Checks of pinned data files (site builds 1122l and 1122m): a certificate over 128 KB kept in a public GitHub
repository at a commit, fetched by the runner outside the sandbox and checked before anything runs, then read by a
Python program as DATA_FILE["<id>"] (read-only) and by a C program on standard input. Without Docker (RUNNER_EXEC=local
runs the programs directly) and without the network (the fetch is replaced). Only for code you wrote yourself.
   python3 tests/test_pinned.py"""
import hashlib, json, os, shutil, sys, tempfile
tmp = tempfile.mkdtemp()
json.dump({'python-3.12-flint': {'bin': os.path.dirname(sys.executable), 'lean_path': []},
           'c-gcc-flint3': {'bin': '/usr/bin', 'lean_path': [], 'versions': {'gcc': 'gcc (local)', 'gmp': '6.3.0', 'mpfr': '4.2.1', 'flint': '3.0.1'}}},
          open(os.path.join(tmp, 'local.json'), 'w'))
os.environ.update(RUNNER_EXEC='local', RUNNER_LOCAL=os.path.join(tmp, 'local.json'))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner
runner.PINNED_WAITS = [0, 0]

C = 'b' * 40
cert = '\n'.join(f'{i} {i * i}' for i in range(20000))  # about 200 KB, over a data post's 128 KB
body = cert.encode()
binary = bytes(range(256)) * 4  # a binary certificate is fine now: DATA_FILE gives bytes
URL = lambda path: f'https://raw.githubusercontent.com/someone/certs/{C}/{path}'
FILES = {URL('star/eta%20cert.txt'): (200, body), URL('bin.dat'): (200, binary)}
SEEN = []


def fake_open(url, dest):
    SEEN.append(url)
    st, b = FILES.get(url, (404, b''))
    if isinstance(b, Exception): raise b
    if st != 200: return st, 0, ''
    open(dest, 'wb').write(b)
    return 200, len(b), hashlib.sha256(b).hexdigest()


runner._open_pinned = fake_open
ref = lambda path='star/eta cert.txt', b=body, **k: dict({'post_id': 'mwpin-000001', 'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b),
                                                          'pinned': {'repo': 'someone/certs', 'commit': C, 'path': path}}, **k)
small = {'post_id': 'mwdata-000002', 'sha256': hashlib.sha256(b'7').hexdigest(), 'text': '7'}
code = 'f = DATA_FILE["mwpin-000001"]\nrows = list(f.lines())\nprint(len(rows), rows[-1], len(f), f.view[0])\nprint(DATA["mwdata-000002"])\nprint(sorted(DATA))\n'
want = f'20000 19999 399960001 {len(body)} 48\n7\n[\'mwdata-000002\']'

cases = []
def case(rec, result, reason=None, matched=None):
    assert rec['result'] == result, rec
    if reason: assert reason in rec['reason'], rec['reason']
    if matched is not None: assert rec.get('matched') is matched, rec
    cases.append(rec)

# Fetched, checked and handed over read-only as DATA_FILE (not as a string in DATA); the record names its hash.
rec = runner.check_python(code, want, [ref(), small])
case(rec, 'passed', matched=True)
assert rec['data'] == [{'post_id': 'mwpin-000001', 'sha256': hashlib.sha256(body).hexdigest()}, {'post_id': 'mwdata-000002', 'sha256': small['sha256']}]
assert SEEN == [URL('star/eta%20cert.txt')], SEEN
# The same file again in this run is not fetched again (kept by its hash).
case(runner.check_python(code, want, [ref(), small]), 'passed', matched=True)
assert len(SEEN) == 1, SEEN
# The file is read-only to the program.
case(runner.check_python('DATA_FILE["mwpin-000001"].view[0] = 1\n', '', [ref()]), 'failed', 'TypeError')
# A binary certificate is fine.
case(runner.check_python('v = DATA_FILE["mwpin-000001"].view\nprint(len(v), v[255], v[256])\n', '1024 255 0', [ref('bin.dat', binary)]), 'passed', matched=True)
# The URL is built from the parts, never taken from the site.
runner.PINNED_CACHE.clear(); SEEN.clear()
case(runner.check_python(code, want, [ref(pinned={'repo': 'someone/certs', 'commit': C, 'path': 'star/eta cert.txt', 'url': 'https://evil.example/x'}), small]), 'passed', matched=True)
assert SEEN == [URL('star/eta%20cert.txt')]
for bad in ({'repo': 'someone/certs', 'commit': 'abc', 'path': 'x'}, {'repo': 'a/b/c', 'commit': C, 'path': 'x'}, {'repo': 'someone/certs', 'commit': C, 'path': '../x'}):
    case(runner.check_python(code, want, [ref(pinned=bad)]), 'refused', 'names its file badly')
# Each check refuses before anything runs; a wrong hash names both.
runner.PINNED_CACHE.clear()
case(runner.check_python(code, want, [ref(sha256='0' * 64)]), 'refused', f"its file has SHA-256 {hashlib.sha256(body).hexdigest()}, not the {'0' * 64} posted")
case(runner.check_python(code, want, [ref(bytes=len(body) - 1)]), 'refused', f'is {len(body)} bytes, not the {len(body) - 1} posted')
case(runner.check_python(code, want, [ref(bytes=runner.PINNED_MAX + 1)]), 'refused', 'over this runner')
case(runner.check_python(code, want, [ref(bytes=None)]), 'refused', 'names its file badly')
case(runner.check_python(code, want, [ref('gone.txt')]), 'refused', 'answered 404 at GitHub')
FILES[URL('moved.txt')] = (301, b'')
case(runner.check_python(code, want, [ref('moved.txt')]), 'refused', 'answered 301')
# GitHub unreachable or failing: an error, so the site offers it again; nothing ran.
FILES[URL('down.txt')] = (503, b'')
case(runner.check_python(code, want, [ref('down.txt')]), 'error', 'waits for the next run')
FILES[URL('net.txt')] = (0, OSError('no route'))
n = len(SEEN)
case(runner.check_python(code, want, [ref('net.txt')]), 'error', 'OSError')
assert len(SEEN) - n == 3, 'tried three times'
# A Lean file never reads a pinned file.
lean = runner.check('theorem t : 1 = 1 := rfl\n', 'leanprover/lean4:v4.35.0', '56a005855ea17e0b0958f73ec801ae140b0a1679', None, [ref()])
assert lean['result'] == 'refused' and 'not pinned files' in lean['reason'], lean
cases.append(lean)
# A C program reads its first data post on standard input and the next on descriptor 3.
if shutil.which('gcc'):
    c = '#include <stdio.h>\nint main(void) { int ch, n = 0, m = 0; while ((ch = getchar()) != EOF) n += ch == 10; FILE *g = fdopen(3, "r"); while ((ch = fgetc(g)) != EOF) m++; printf("%d %d\\n", n + 1, m); return 0; }\n'
    case(runner.check_c(c, 'c', '20000 1', [ref(), small], seconds=60), 'passed', matched=True)
print(f'pinned data: {len(cases)} cases passed')
