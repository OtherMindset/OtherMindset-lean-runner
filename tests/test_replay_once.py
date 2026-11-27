#!/usr/bin/env python3
"""An import goes through the kernel replay once per run (27 Nov 2026): a chain's later files no longer replay the
files before them again. Main is replayed every time; a changed module is replayed again; a failed replay is not
remembered. No Docker, no Lean: the sandbox is a stand-in.   python3 tests/test_replay_once.py"""
import hashlib, json, os, sys, tempfile
os.environ['OLEAN_CACHE_DIR'] = tempfile.mkdtemp()
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner

KEY = 'lean-test'
runner.IMAGES[KEY] = {'label': 'Lean (test)', 'version_line': 'Lean 4 (test)', 'mathlib': None, 'replay': ['leanchecker', 'Main'],
                      'report': 'report.lean', 'report_imports': 'report_imports.lean'}
runner.choose_image = lambda code, toolchain=None, mathlib=None: (KEY, '')
runner.image_digest = lambda key: 'sha256:test'
runner.prescreen = lambda code: None

replayed, reject = [], set()


def box(image, cmd, mounts, seconds, workdir, **kw):
    """The stand-in sandbox: "lean -o" writes a module whose bytes are its source; leanchecker records what it
    replays; the report prints one theorem."""
    if cmd[:2] == ['lean', '-o']:
        out = os.path.join(mounts['/out'], os.path.basename(cmd[2]))
        with open(os.path.join(mounts['/job'], cmd[3]), 'rb') as f, open(out, 'wb') as g: g.write(b'olean:' + f.read())
        return 0, ''
    if cmd[0] == 'leanchecker':
        replayed.append(cmd[-1])
        return (1, "declaration 'bad' failed") if cmd[-1] in reject else (0, '')
    if cmd[:2] == ['lean', '--run']:
        if cmd[3] == 'axioms':
            return 0, json.dumps({'theorems': [{'name': 't', 'axioms': ['propext']}], 'declared_axioms': []})
        return 0, json.dumps({'statements': [{'name': 't', 'statement': 'True'}]})
    raise AssertionError(cmd)


runner.run_box = box


def imp(n, code=None):
    code = code or f'theorem p{n} : True := trivial -- file {n}'
    return {'post_id': f'mwchain{n:02d}-aaaaaa', 'module': f'LongTable.P_mwchain{n:02d}_aaaaaa', 'code': code,
            'code_sha256': hashlib.sha256(code.encode()).hexdigest()}


chain = [imp(n) for n in range(30)]
ok = 0
r = runner.check('theorem t : True := trivial', imports=chain[:10])
assert r['result'] == 'passed', r
assert replayed == ['Main'] + [i['module'] for i in chain[:10]], replayed
ok += 1; print('  ok the first job replays Main and each of its 10 imports')

replayed.clear()
r = runner.check('theorem t : True := trivial -- the next file', imports=chain[:30])
assert r['result'] == 'passed', r
assert replayed == ['Main'] + [i['module'] for i in chain[10:30]], replayed
ok += 1; print('  ok the next job replays Main and only the 20 imports not yet replayed in this run')

replayed.clear()
r = runner.check('theorem t : True := trivial -- a third', imports=chain[:30])
assert replayed == ['Main'], replayed
assert r['reason'] == 'build passed; kernel replay passed; every theorem within propext, Classical.choice, Quot.sound'
ok += 1; print('  ok a third job replays only Main; what the site is told is unchanged')

# Different compiled bytes under the same module name are replayed again.
other = imp(3, 'theorem p3 : True := by trivial -- other code, same module')
replayed.clear()
runner.check('theorem t : True := trivial -- a fourth', imports=[other])
assert replayed == ['Main', other['module']], replayed
ok += 1; print('  ok a module whose compiled bytes differ is replayed again')

# A replay that fails is not remembered, and the job fails as before.
bad = imp(40)
reject.add(bad['module'])
r = runner.check('theorem t : True := trivial -- uses a bad import', imports=[bad])
assert r['result'] == 'failed' and 'in the import LongTable.P_mwchain40_aaaaaa' in r['reason'], r
reject.clear(); replayed.clear()
r = runner.check('theorem t : True := trivial -- uses it again', imports=[bad])
assert replayed == ['Main', bad['module']] and r['result'] == 'passed', (replayed, r)
ok += 1; print('  ok a failed replay is not remembered: the next job replays that import again')


# 27 Nov 2026: an import found in the cache still has its toolchain checked, so the answer doesn't depend on whether an
# earlier job built it (the sandbox case l7idx_b2.lean@import-without-toolchain passed only after a case that built it).
real_choose = runner.choose_image
named = dict(chain[0])
runner.choose_image = lambda code, toolchain=None, mathlib=None: (KEY, '') if toolchain == 'v4.35.0' or 'Lean' in code else (None, "the file doesn't say which Lean version")
named.update(toolchain_requested='v4.35.0')
r = runner.check('-- Lean 4\ntheorem t : True := trivial -- with its toolchain', imports=[named])
assert r['result'] == 'passed', r
r = runner.check('-- Lean 4\ntheorem t : True := trivial -- without', imports=[dict(chain[0])])
assert r['result'] == 'unsupported' and 'the import #mwchain00-aaaaaa' in r['reason'], r
runner.choose_image = real_choose
print("  ok an import already in the cache is still refused when it doesn't name its toolchain")
print('replay once and imports: all passed')
