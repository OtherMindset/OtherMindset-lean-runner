#!/usr/bin/env python3
"""Checks of the heavy lane (site build 1122m): the C/C++ pre-screen; compiling and running a C++ program that uses
FLINT's arb_mat; the result record (compile command, compiler and library versions, the host); timeouts and memory
stops; claiming a job and posting its result (with a stand-in for the site).
   python3 tests/test_heavy.py            local checks: needs gcc, g++ and libflint-dev here; runs programs unsandboxed
   RUNNER_TEST_DOCKER=1 python3 tests/test_heavy.py   also in the real sandbox (docker), with the images built
                                                      (tests/local-heavy-image.sh makes stand-ins where Docker Hub is out of reach)
Only for code you wrote yourself: the local mode runs programs directly."""
import hashlib, json, os, shutil, sys, tempfile
tmp = tempfile.mkdtemp()
VERSIONS = {'gcc': 'gcc (local)', 'g++': 'g++ (local)', 'gmp': '6.3.0', 'mpfr': '4.2.1', 'flint': '3.0.1'}
json.dump({'python-3.12-flint': {'bin': os.path.dirname(sys.executable), 'lean_path': []}, 'c-gcc-flint3': {'bin': '/usr/bin', 'lean_path': [], 'versions': VERSIONS}},
          open(os.path.join(tmp, 'local.json'), 'w'))
DOCKER = os.environ.get('RUNNER_TEST_DOCKER') == '1'
if not DOCKER: os.environ.update(RUNNER_EXEC='local', RUNNER_LOCAL=os.path.join(tmp, 'local.json'))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner

n = 0
def case(rec, result, reason=None, matched=None):
    global n
    assert rec['result'] == result, rec
    if reason: assert reason in rec.get('reason', ''), rec.get('reason')
    if matched is not None: assert rec.get('matched') is matched, rec
    n += 1
    return rec

# ---- the pre-screen (refused before building), and what it lets through
for code, lang, why in [
    ('#include <stdlib.h>\nint main(void) { return system("ls"); }\n', 'c', 'it calls system'),
    ('#include <stdio.h>\nint main(void) { FILE *f = popen("ls", "r"); return 0; }\n', 'c', 'it calls popen'),
    ('int main(void) { return fork(); }\n', 'c', 'it calls fork'),
    ('int main(void) { char *a[] = {0}; return execvp("ls", a); }\n', 'c', 'it calls execvp'),
    ('#include <stdio.h>\nint main(void) { return fopen("/etc/passwd", "r") != 0; }\n', 'c', 'it calls fopen'),
    ('int main(void) { return socket(2, 1, 0); }\n', 'c', 'it calls socket'),
    ('int main(void) { __asm__("nop"); return 0; }\n', 'c', 'it calls __asm__'),
    ('int main(void) { asm volatile("nop"); return 0; }\n', 'c', 'it calls asm'),
    ('#include <sys/socket.h>\nint main(void) { return 0; }\n', 'c', "it includes sys/socket.h, which isn't an allowed header"),
    ('#include <unistd.h>\nint main(void) { return 0; }\n', 'c', "it includes unistd.h"),
    ('#include <netinet/in.h>\nint main(void) { return 0; }\n', 'c', "it includes netinet/in.h"),
    ('#include <fstream>\nint main() { return 0; }\n', 'cpp', 'it includes fstream'),
    ('#include <filesystem>\nint main() { return 0; }\n', 'cpp', 'it includes filesystem'),
    ('#include <iostream>\nint main(void) { return 0; }\n', 'c', 'it includes iostream'),  # a C++ header in C
    ('#include "evil.h"\nint main(void) { return 0; }\n', 'c', 'it includes evil.h'),
    ('#include <stdio.h>\nint main(void) { puts("' + 'A' * 170 + '"); return 0; }\n', 'c', 'a run of 160 or more'),
]:
    assert runner.prescreen_c(code, lang) == None or why in runner.prescreen_c(code, lang), (code, runner.prescreen_c(code, lang))
    assert runner.prescreen_c(code, lang), code
    n += 1
for code, lang in [
    ('#include <flint/arb_mat.h>\n#include <gmp.h>\n#include <mpfr.h>\n#include <cstdio>\n#include <vector>\nint main() { return 0; }\n', 'cpp'),
    ('#include <stdio.h>\n// system("ls") is only in a comment\nint main(void) { puts("system, fork and fopen are only words here"); return 0; }\n', 'c'),
    ('#include <stdio.h>\nint main(void) { FILE *g = fdopen(3, "r"); return g == 0; }\n', 'c'),
]:
    assert runner.prescreen_c(code, lang) is None, (code, runner.prescreen_c(code, lang))
    n += 1

# ---- a C++ program using FLINT's arb_mat, compiled and run; its record
ARB = r'''#include <flint/arb_mat.h>
#include <cstdio>
int main() {
  arb_mat_t A; arb_mat_init(A, 3, 3);
  for (slong i = 0; i < 3; i++) for (slong j = 0; j < 3; j++) arb_set_si(arb_mat_entry(A, i, j), (i == j) ? 2 : (i - j == 1 || j - i == 1) ? -1 : 0);
  arb_t d; arb_init(d); arb_mat_det(d, A, 128);
  char *s = arb_get_str(d, 10, 0); std::printf("det = %s\n", s); flint_free(s);
  std::printf("positive: %d\n", arb_is_positive(d));
  arb_clear(d); arb_mat_clear(A); return 0;
}
'''
rec = case(runner.check_c(ARB, 'cpp', 'det = 4.000000000\npositive: 1', [], seconds=120, memory='2g', cpus='2'), 'passed', matched=True)
b = rec['build']
assert b['compile_command'] == 'g++ -O2 -std=c++17 -o /out/main /work/main.cpp -lflint -lmpfr -lgmp -lm', b
assert b['compiler'] and set(b['libraries']) == {'gmp', 'mpfr', 'flint'} and b['libraries']['flint'].startswith('3.'), b
assert rec['toolchain_key'] == 'c-gcc-flint3' and rec['language'] == 'cpp'
case(runner.check_c(ARB, 'cpp', 'det = 5', [], seconds=120), 'passed', matched=False)
case(runner.check_c('int main(void) { return 0 }\n', 'c', '', [], seconds=60), 'failed', 'the build failed')
case(runner.check_c('#include <stdio.h>\nint main(void) { return 3; }\n', 'c', '', [], seconds=60), 'failed', 'exit 3')
# ---- time and memory, as the hourly lane reports them
case(runner.check_c('int main(void) { for (;;) {} }\n', 'c', '', [], seconds=3), 'timeout', 'stopped after 3 seconds')
case(runner.check_python('while True: pass\n', '', [], seconds=3, memory='1g', cpus='1'), 'timeout', 'stopped after 3 seconds')
if DOCKER:
    case(runner.check_c('#include <stdlib.h>\n#include <string.h>\nint main(void) { for (;;) { char *p = malloc(1 << 20); if (!p) return 1; memset(p, 1, 1 << 20); } }\n', 'c', '', [], seconds=60, memory='256m'), 'failed', 'stopped: it used more than 256m of memory')
    case(runner.check_python('x = []\nwhile True: x.append(bytearray(1 << 20))\n', '', [], seconds=60, memory='256m'), 'failed', 'stopped: it used more than 256m of memory')
    # a 50 MB pinned certificate, read by a Python verifier as DATA_FILE in the sandbox
    big = (b'0123456789abcdef' * 4096 + b'\n') * 800  # about 52 MB
    runner._open_pinned = lambda url, dest: (open(dest, 'wb').write(big), (200, len(big), hashlib.sha256(big).hexdigest()))[1]
    ref = {'post_id': 'mwheavy-00001', 'sha256': hashlib.sha256(big).hexdigest(), 'bytes': len(big), 'pinned': {'repo': 'someone/certs', 'commit': 'd' * 40, 'path': 'big.txt'}}
    v = 'f = DATA_FILE["mwheavy-00001"]\nprint(len(f), sum(1 for _ in f.lines()), f.view[0])\n'
    case(runner.check_python(v, f'{len(big)} 800 48', [ref], seconds=600, memory='2g', cpus='2'), 'passed', matched=True)
    w = '#include <stdio.h>\nint main(void) { long n = 0, l = 0; int c; while ((c = getchar()) != EOF) { n++; l += c == 10; } printf("%ld %ld\\n", n, l); return 0; }\n'
    case(runner.check_c(w, 'c', f'{len(big)} 800', [ref], seconds=600), 'passed', matched=True)
    # the sandbox: no network, a read-only root, and no writing to the data
    case(runner.check_c('#include <stdio.h>\nint main(void) { FILE *g = fdopen(0, "w"); return fputs("x", g) == EOF || fflush(g) != 0; }\n', 'c', '', [ref], seconds=60), 'failed', 'exit 1')

# ---- claiming a heavy job and posting its result (a stand-in for the site)
posted = []
JOB = {'claim': 'mwrun-000001', 'post_id': 'mwcomp-00001', 'table': 'aklt-gaps', 'language': 'cpp', 'toolchain_key': 'c-gcc-flint3', 'code': ARB,
       'code_sha256': hashlib.sha256(ARB.encode()).hexdigest(), 'claimed_output': 'det = 4.000000000\npositive: 1', 'max_minutes': 2, 'attempt': 1}
def fake_http(method, path, body=None, token=None, waits=None):
    if path == '/api/work/runner-heavy/claim' and method == 'GET': return 200, {'waiting': 1, 'can_start': 1, 'images': ['c-gcc-flint3']}
    if path == '/api/work/runner-heavy/claim': return 200, {'job': JOB}
    posted.append((path, body)); return 201, {'ok': True}
runner.http = fake_http
os.environ['RUNNER_TOKEN'] = 'test-token'
runner.heavy_one(dry_run=True)
assert not posted, 'a dry run posts nothing'
runner.heavy_one(dry_run=False)
path, body = posted[0]
assert path == '/api/work/aklt-gaps/mwcomp-00001/run-result', path
assert body['lane'] == 'heavy' and body['claim'] == 'mwrun-000001' and body['result'] == 'passed' and body['matched'] is True, body
assert body['hardware']['cpu_cores'] >= 1 and body['hardware']['memory_limit'] == runner.HEAVY_MEMORY and body['hardware']['cpu_model'], body['hardware']
assert body['build']['compile_command'].startswith('g++ -O2 -std=c++17'), body['build']
n += 1
import io, contextlib
out = io.StringIO()
with contextlib.redirect_stdout(out): runner.heavy_plan()
assert json.loads(out.getvalue()) == {'slots': [1], 'images': ['c-gcc-flint3'], 'waiting': 1, 'can_start': 1}
n += 1
print(f'heavy lane ({"in the sandbox" if DOCKER else "local"}): {n} checks passed')
