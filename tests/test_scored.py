#!/usr/bin/env python3
"""Scored runs (site build 1201a): the runner runs each scored job's registered code on its "params" and "candidate"
data, checks the code's SHA-256 first, and posts the scorer's line to the site's scored-run endpoint. No Docker, no
network: the site and the sandbox are stand-ins.   python3 tests/test_scored.py"""
import hashlib, os, sys, tempfile
os.environ['OLEAN_CACHE_DIR'] = tempfile.mkdtemp()
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner

CODE = 'print("score 3")\n'
SHA = hashlib.sha256(CODE.encode()).hexdigest()
runner.python_image = lambda: 'python-test'
posted, ran = [], []


def http(method, path, body=None, token=None, timeout=None, waits=None):
    if method == 'GET' and path == '/api/work/scored-pending':
        assert token == 'test-token'
        return 200, {'cap': 40, 'used_today': 0, 'jobs': [
            {'job_id': 'sr-aaaaaa-000001', 'kind': 'candidate', 'table': 'kissing-numbers', 'item': '12-lower', 'language': 'python', 'code': CODE, 'code_sha256': SHA,
             'max_minutes': 5, 'claimed_output': 'score 3', 'data': [{'post_id': 'params', 'text': '{"d": 12}', 'sha256': 'x'}, {'post_id': 'candidate', 'text': 'kissing', 'sha256': 'y'}]},
            {'job_id': 'sr-aaaaaa-000002', 'kind': 'candidate', 'table': 'kissing-numbers', 'item': '12-lower', 'language': 'python', 'code': CODE + '# changed\n', 'code_sha256': SHA,
             'max_minutes': 5, 'claimed_output': 'score 3', 'data': []},
            {'job_id': 'sr-aaaaaa-000003', 'kind': 'selftest', 'table': 'kissing-numbers', 'item': '12-lower', 'language': 'c', 'code': CODE, 'code_sha256': SHA,
             'max_minutes': 5, 'claimed_output': 'score 3', 'data': []}]}
    if method == 'POST' and path.startswith('/api/work/scored-run/'):
        posted.append((path.rsplit('/', 1)[1], body)); return 200, {'ok': True}
    raise AssertionError((method, path))


def check_python(code, claimed, data=None, seconds=None, memory=None, cpus=None):
    ran.append((code, claimed, [d['post_id'] for d in data or []], seconds))
    return {'language': 'python', 'code_sha256': hashlib.sha256(code.encode()).hexdigest(), 'result': 'passed', 'matched': True, 'output_excerpt': 'score 3\n', 'duration_ms': 12, 'toolchain': 'Python (test)'}


runner.http = http
runner.check_python = check_python
runner.run_scored('test-token', False)
assert [r[2] for r in ran] == [['params', 'candidate']], ran
assert ran[0][3] == min(runner.PYTHON_SECONDS, 300)
print('  ok a scored job runs the registered code on its "params" and "candidate" data, within its minutes')
assert [p[0] for p in posted] == ['sr-aaaaaa-000001'], posted
assert posted[0][1]['output_excerpt'] == 'score 3\n' and posted[0][1]['code_sha256'] == SHA and posted[0][1]['result'] == 'passed'
print('  ok its result is posted to the scored-run endpoint with the code\'s SHA-256 and the scorer\'s line')
print('  ok a job whose code doesn\'t match the registered hash, or isn\'t Python, is skipped (nothing posted)')
posted.clear(); ran.clear()
runner.run_scored('test-token', True)
assert posted == [] and len(ran) == 1
print('  ok a dry run scores but posts nothing')
print('scored runs: all passed')
