#!/usr/bin/env python3
"""Executable tests and known values (site build 1201dd, the owner's handoff 45, Part 2.2 and Part 3 item 4): the
report's instances are kept; a post's test runs on the Python image and only its exit code counts; the loop posts
test-result (passed, failed, timeout, error) after the audits. Stand-ins for the sandbox and the site.
    python3 tests/test_tests.py"""
import hashlib, json, os, sys, tempfile
os.environ['OLEAN_CACHE_DIR'] = tempfile.mkdtemp()
os.environ['TABLES'] = 'oeis-new-terms'
os.environ['RUNNER_AUDITS_PER_RUN'] = '0'
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner

passed = 0


def ok(m):
    global passed
    passed += 1
    print('  ok', m)


# 1. Instances (known values) from the report.
line = json.dumps({'theorems': [
    {'name': 'sq_formula', 'axioms': [], 'nonvacuity': {'result': 'no_hypotheses', 'hypotheses': 0}, 'instances': ['sq_three', 'bad name!'], 'closed': False},
    {'name': 'sq_three', 'axioms': [], 'nonvacuity': {'result': 'no_hypotheses', 'hypotheses': 0}, 'instances': [], 'closed': True},
    {'name': 'old', 'axioms': []}], 'declared_axioms': []})
rep = runner.parse_report(line, 'axioms')
got = {t['name']: (t.get('instances'), t.get('closed')) for t in rep['theorems']}
assert got == {'sq_formula': (['sq_three'], False), 'sq_three': ([], True), 'old': (None, None)}, got
ok('1. the report\'s instances (names only) and whether a theorem is closed are kept; a report without them gives neither')

# 2. run_test: only the exit code counts.
runner.python_image = lambda: 'python-test'
runner.IMAGES['python-test'] = {'label': 'Python (test)'}
runner.image_digest = lambda key: 'sha256:py'
seen = []


def box(image, cmd, mounts, seconds, workdir, split=False, **kw):
    src = open(os.path.join(mounts['/work'], 'main.py')).read()
    seen.append(src)
    if 'LOOP' in src: return None, '', ''
    if 'BOOM' in src: return 1, '', 'Traceback\nAssertionError: BOOM'
    return 0, 'some output that matches nothing', ''


runner.run_box = box
job = lambda test: {'test': test}
r = runner.run_test(job('assert 1 == 1  # fine'))
assert r['result'] == 'passed' and r['exit_code'] == 0 and r['test_sha256'] == hashlib.sha256(b'assert 1 == 1  # fine').hexdigest(), r
r = runner.run_test(job('raise AssertionError("BOOM")'))
assert r['result'] == 'failed' and r['exit_code'] == 1 and 'BOOM' in r['reason'], r
r = runner.run_test(job('while True: pass  # LOOP'))
assert r['result'] == 'timeout', r
ok('2. a test passes on exit 0 whatever it prints, fails on a non-zero exit (with the reason), and a test stopped at the limit is "timeout"')

# 3. The loop posts test-result.
T1, T2 = 'assert 2 + 2 == 4', 'assert 2 + 2 == 5, "BOOM"'
posts = []


def http(method, path, body=None, token=None, waits=None, timeout=None):
    if method == 'GET' and 'runner_pending=1' in path:
        if 'language=python' in path:
            assert '&tests=1' in path
            return 200, {'pending': [], 'tests': [{'post_id': 'p1', 'test': T1, 'test_sha256': hashlib.sha256(T1.encode()).hexdigest()},
                                                   {'post_id': 'p2', 'test': T2, 'test_sha256': hashlib.sha256(T2.encode()).hexdigest()},
                                                   {'post_id': 'p3', 'test': T1, 'test_sha256': 'f' * 64}]}
        return 200, {'pending': []}
    if method == 'POST': posts.append((path, body))
    return 200, {}


runner.http = http
runner.load_cache = lambda: 0
runner.prune_cache = lambda: None
os.environ['RUNNER_TOKEN'] = 'test-token'
runner.loop(False, 50)
done = {p: b['result'] for p, b in posts if p.endswith('/test-result')}
assert done == {'/api/work/oeis-new-terms/p1/test-result': 'passed', '/api/work/oeis-new-terms/p2/test-result': 'failed'}, done
assert not any(p.endswith('/run-result') for p, _ in posts)
ok('3. the loop runs each test once, posts test-result (never run-result), and skips a test whose code doesn\'t match its hash')
print(f'tests: {passed} passed')
