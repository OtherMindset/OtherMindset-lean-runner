#!/usr/bin/env python3
"""Checks of pinned data files (site build 1122l): a certificate over 128 KB kept in a public GitHub repository at a
commit, fetched by the runner outside the sandbox and checked before anything runs. Without Docker (RUNNER_EXEC=local
runs python3 directly) and without the network (the fetch is replaced). Only for code you wrote yourself.
   python3 tests/test_pinned.py"""
import hashlib, json, os, sys, tempfile
tmp = tempfile.mkdtemp()
json.dump({'python-3.12-flint': {'bin': os.path.dirname(sys.executable), 'lean_path': []}}, open(os.path.join(tmp, 'local.json'), 'w'))
os.environ.update(RUNNER_EXEC='local', RUNNER_LOCAL=os.path.join(tmp, 'local.json'))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner
runner.PINNED_WAITS = [0, 0]

C = 'b' * 40
cert = '\n'.join(f'{i} {i * i}' for i in range(20000))  # about 200 KB, over a data post's 128 KB
body = cert.encode()
FILES = {f'https://raw.githubusercontent.com/someone/certs/{C}/star/eta%20cert.txt': (200, body)}
SEEN = []


def fake_open(url):
    SEEN.append(url)
    if url in FILES:
        st, b = FILES[url]
        if isinstance(b, Exception): raise b
        return st, b
    return 404, b''


runner._open_pinned = fake_open
ref = lambda **k: dict({'post_id': 'mwpin-000001', 'sha256': hashlib.sha256(body).hexdigest(), 'bytes': len(body),
                        'pinned': {'repo': 'someone/certs', 'commit': C, 'path': 'star/eta cert.txt'}}, **k)
small = {'post_id': 'mwdata-000002', 'sha256': hashlib.sha256(b'7').hexdigest(), 'text': '7'}
code = 'rows = DATA["mwpin-000001"].split("\\n")\nprint(len(rows), rows[-1])\nprint(DATA["mwdata-000002"])\n'
want = '20000 19999 399960001\n7'

cases = []
def case(rec, result, reason=None, matched=None):
    assert rec['result'] == result, rec
    if reason: assert reason in rec['reason'], rec['reason']
    if matched is not None: assert rec.get('matched') is matched, rec
    cases.append(rec)

# The file is fetched, checked and handed over like any data post; the record names its hash.
rec = runner.check_python(code, want, [ref(), small])
case(rec, 'passed', matched=True)
assert rec['data'] == [{'post_id': 'mwpin-000001', 'sha256': hashlib.sha256(body).hexdigest()}, {'post_id': 'mwdata-000002', 'sha256': small['sha256']}]
assert SEEN == [f'https://raw.githubusercontent.com/someone/certs/{C}/star/eta%20cert.txt'], SEEN
# The URL is built from the parts, never taken from the site.
case(runner.check_python(code, want, [ref(pinned={'repo': 'someone/certs', 'commit': C, 'path': 'star/eta cert.txt', 'url': 'https://evil.example/x'}), small]), 'passed', matched=True)
assert all(u.startswith('https://raw.githubusercontent.com/someone/certs/') for u in SEEN)
for bad in ({'repo': 'someone/certs', 'commit': 'abc', 'path': 'x'}, {'repo': 'a/b/c', 'commit': C, 'path': 'x'}, {'repo': 'someone/certs', 'commit': C, 'path': '../x'}):
    case(runner.check_python(code, want, [ref(pinned=bad)]), 'refused', 'names its file badly')
# Each check refuses before anything runs.
case(runner.check_python(code, want, [ref(sha256='0' * 64)]), 'refused', "doesn't match its SHA-256")
case(runner.check_python(code, want, [ref(bytes=len(body) - 1)]), 'refused', f'is {len(body)} bytes, not the {len(body) - 1} posted')
case(runner.check_python(code, want, [ref(bytes=runner.PINNED_MAX + 1)]), 'refused', 'over this runner')
case(runner.check_python(code, want, [ref(pinned={'repo': 'someone/certs', 'commit': C, 'path': 'gone.txt'})]), 'refused', 'answered 404 at GitHub')
FILES[f'https://raw.githubusercontent.com/someone/certs/{C}/moved.txt'] = (301, b'')
case(runner.check_python(code, want, [ref(pinned={'repo': 'someone/certs', 'commit': C, 'path': 'moved.txt'})]), 'refused', 'answered 301')
for name, b in (('nul.txt', b'1\x002'), ('latin.txt', b'caf\xe9')):
    FILES[f'https://raw.githubusercontent.com/someone/certs/{C}/{name}'] = (200, b)
    case(runner.check_python(code, want, [ref(sha256=hashlib.sha256(b).hexdigest(), bytes=len(b), pinned={'repo': 'someone/certs', 'commit': C, 'path': name})]), 'refused', 'NUL' if b'\x00' in b else 'UTF-8')
case(runner.check_python(code, want, [ref(bytes=40 * 2**20), ref(post_id='mwpin-000003', bytes=40 * 2**20)]), 'refused', 'come to 83886080 bytes')
runner.PINNED_MAX = 64 * 2**20  # each under the cap, together over it
case(runner.check_python(code, want, [ref(bytes=40 * 2**20), ref(post_id='mwpin-000003', bytes=40 * 2**20)]), 'refused', 'more than 67108864')
runner.PINNED_MAX = 32 * 2**20
# GitHub unreachable or failing: an error, so the site offers it again in the next run; nothing ran.
FILES[f'https://raw.githubusercontent.com/someone/certs/{C}/down.txt'] = (503, b'')
case(runner.check_python(code, want, [ref(pinned={'repo': 'someone/certs', 'commit': C, 'path': 'down.txt'})]), 'error', 'waits for the next run')
FILES[f'https://raw.githubusercontent.com/someone/certs/{C}/net.txt'] = (0, OSError('no route'))
n = len(SEEN)
case(runner.check_python(code, want, [ref(pinned={'repo': 'someone/certs', 'commit': C, 'path': 'net.txt'})]), 'error', 'OSError')
assert len(SEEN) - n == 3, 'tried three times'
# A Lean file never reads a pinned file.
lean = runner.check('theorem t : 1 = 1 := rfl\n', 'leanprover/lean4:v4.35.0', '56a005855ea17e0b0958f73ec801ae140b0a1679', None, [ref()])
assert lean['result'] == 'refused' and 'not pinned files' in lean['reason'], lean
cases.append(lean)
print(f'pinned data: {len(cases)} cases passed')
