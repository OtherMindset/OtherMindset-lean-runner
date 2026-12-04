#!/usr/bin/env python3
"""The Lean audit (site build 1201z, the owner's handoff 45, Part 3 item 3): the report's non-vacuity is kept, strictly
checked; audits run after the run's own jobs, kissing-number certificates first, within RUNNER_AUDITS_PER_RUN; each
posts only non-vacuity to run-audit (never a run-result); an audit whose build doesn't pass posts nothing.
No Docker, no Lean: the sandbox and the site are stand-ins.   python3 tests/test_audit.py"""
import hashlib, json, os, sys, tempfile
os.environ['OLEAN_CACHE_DIR'] = tempfile.mkdtemp()
os.environ['TABLES'] = 'yang-mills,kissing-numbers'
os.environ['RUNNER_AUDITS_PER_RUN'] = '1'
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner

KEY = 'lean-test'
runner.IMAGES[KEY] = {'label': 'Lean (test)', 'version_line': 'Lean 4 (test)', 'mathlib': None, 'replay': ['leanchecker', 'Main'],
                      'report': 'report.lean', 'report_imports': 'report_imports.lean'}
runner.choose_image = lambda code, toolchain=None, mathlib=None: (KEY, '')
runner.image_digest = lambda key: 'sha256:test'
runner.prescreen = lambda code: None
runner.python_image = lambda: None
passed = 0


def ok(m):
    global passed
    passed += 1
    print('  ok', m)


# 1. The report's non-vacuity, strictly checked.
line = json.dumps({'theorems': [
    {'name': 'a', 'axioms': ['propext'], 'nonvacuity': {'result': 'witnessed', 'hypotheses': 1, 'witness': 'a_w'}},
    {'name': 'b', 'axioms': [], 'nonvacuity': {'result': 'witnessed', 'hypotheses': 1}},
    {'name': 'c', 'axioms': [], 'nonvacuity': {'result': 'proved', 'hypotheses': 1}},
    {'name': 'd', 'axioms': [], 'nonvacuity': {'result': 'unwitnessed', 'hypotheses': 2}},
    {'name': 'e', 'axioms': []},
    {'name': 'f', 'axioms': [], 'nonvacuity': {'result': 'witnessed', 'hypotheses': 1, 'witness': 'f_w', 'universes': ['u_1 := 0', 'v := 1']}},
    {'name': 'g', 'axioms': [], 'nonvacuity': {'result': 'witnessed', 'hypotheses': 1, 'witness': 'g_w', 'universes': ['u := 0\nX']}},
    {'name': 'h', 'axioms': [], 'nonvacuity': {'result': 'unwitnessed', 'hypotheses': 1, 'universes': ['u := 0']}}], 'declared_axioms': []})
rep = runner.parse_report('noise\n' + line, 'axioms')
nv = {t['name']: t.get('nonvacuity') for t in rep['theorems']}
assert nv == {'a': {'result': 'witnessed', 'hypotheses': 1, 'witness': 'a_w'}, 'b': None, 'c': None, 'd': {'result': 'unwitnessed', 'hypotheses': 2}, 'e': None,
              'f': {'result': 'witnessed', 'hypotheses': 1, 'witness': 'f_w', 'universes': ['u_1 := 0', 'v := 1']},
              'g': {'result': 'witnessed', 'hypotheses': 1, 'witness': 'g_w'}, 'h': {'result': 'unwitnessed', 'hypotheses': 1}}, nv
ok('1. the report\'s non-vacuity is kept when well formed; a witness with no name or an unknown result is dropped; a witness\'s universe levels are kept when well formed')

# 2. Audits in the loop.
FAIL_CODE = 'theorem broken : True := trivial'


def box(image, cmd, mounts, seconds, workdir, **kw):
    if cmd[:2] == ['lean', '-o']:
        src = open(os.path.join(mounts['/job'], cmd[3])).read()
        if src.strip().endswith(FAIL_CODE): return 1, 'error: boom'
        with open(os.path.join(mounts['/out'], os.path.basename(cmd[2])), 'wb') as g: g.write(b'olean:' + src.encode())
        return 0, ''
    if cmd[0] == 'leanchecker': return 0, ''
    if cmd[:2] == ['lean', '--run']:
        if cmd[3] == 'axioms':
            return 0, json.dumps({'theorems': [{'name': 't', 'axioms': ['propext'], 'nonvacuity': {'result': 'no_hypotheses', 'hypotheses': 0}}], 'declared_axioms': []})
        return 0, json.dumps({'statements': [{'name': 't', 'statement': 'True'}]})
    raise AssertionError(cmd)


runner.run_box = box
runner.load_cache = lambda: 0
runner.prune_cache = lambda: None


def job(slug, pid, code, posted):
    return {'post_id': pid, 'table': slug, 'language': 'lean', 'audit': True, 'code': code, 'code_sha256': hashlib.sha256(code.encode()).hexdigest(), 'posted': posted}


AUD = {'yang-mills': [job('yang-mills', 'ym-old', 'theorem t : True := trivial -- ym', '2026-11-01'), job('yang-mills', 'ym-broken', FAIL_CODE, '2026-11-02')],
       'kissing-numbers': [job('kissing-numbers', 'kn-1', 'theorem t : True := trivial -- kn', '2026-11-20')]}
posts, asked = [], []


def http(method, path, body=None, token=None, waits=None, timeout=None):
    if method == 'GET' and 'runner_pending=1' in path:
        asked.append(path)
        slug = path.split('/api/work/')[1].split('?')[0]
        return 200, {'pending': [], 'runner_builds_today': 0, 'runner_builds_today_table': 0, 'audits': AUD.get(slug, [])}
    if method == 'POST':
        posts.append((path, body))
        return 200, {'ok': True}
    return 200, {}


runner.http = http
os.environ['RUNNER_TOKEN'] = 'test-token'
runner.loop(False, 50)
assert all('&audit=1' in p for p in asked), asked
done = [(p, b) for p, b in posts if p.endswith('/run-audit')]
assert [p for p, _ in done] == ['/api/work/kissing-numbers/kn-1/run-audit'], posts
assert done[0][1] == {'code_sha256': AUD['kissing-numbers'][0]['code_sha256'], 'theorems': [{'name': 't', 'nonvacuity': {'result': 'no_hypotheses', 'hypotheses': 0}}]}
assert not any(p.endswith('/run-result') for p, _ in posts), 'an audit never posts a result'
ok('2. audits go after the run\'s jobs, kissing-number certificates first, at most RUNNER_AUDITS_PER_RUN (2: kn-1, then ym-old\'s turn is taken by the order, ym-broken\'s failed build posts nothing); only run-audit is posted')

# 3. With room for all, the failing build still posts nothing, and the others post.
posts.clear(); runner.AUDITS_PER_RUN = 5
runner.loop(False, 50)
done = [p for p, _ in posts if p.endswith('/run-audit')]
assert done == ['/api/work/kissing-numbers/kn-1/run-audit', '/api/work/yang-mills/ym-old/run-audit'], done
ok('3. an audit whose build doesn\'t pass posts nothing; the rest post their non-vacuity')
print(f'audit: {passed} passed')
