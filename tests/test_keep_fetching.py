#!/usr/bin/env python3
"""A run asks the site again when its answer held jobs back (27 Nov 2026): run #231 built 18 of 43 waiting files and
stopped, because the site sends about 6 MB at a time. No Docker, no network: the site and the sandbox are stand-ins.
    python3 tests/test_keep_fetching.py"""
import os, sys, tempfile
os.environ['OLEAN_CACHE_DIR'] = tempfile.mkdtemp()
os.environ['TABLES'] = 'yang-mills'
os.environ['RUNNER_DAILY_CAP'] = '600'
os.environ['RUNNER_TOKEN'] = 'test-token'
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner

KEY = 'lean-test'
runner.IMAGES[KEY] = {'label': 'Lean (test)'}
runner.choose_image = lambda code, toolchain=None, mathlib=None: (KEY, '')
runner.python_image = lambda: None
runner.heartbeat = lambda *a, **k: None
runner.prune_cache = lambda: None
runner.load_cache = lambda: 0

site = {'waiting': [f'mwjob{n:03d}-aaaaaa' for n in range(43)], 'calls': 0, 'per_answer': 18, 'posted': []}


def http(method, path, body=None, token=None, timeout=None):
    if method == 'GET' and 'runner_pending=1' in path:
        site['calls'] += 1
        give = site['waiting'][:site['per_answer']]
        held = len(site['waiting']) - len(give)
        return 200, {'pending': [{'post_id': p, 'language': 'lean', 'code': f'-- {p}'} for p in give],
                     'runner_builds_today': len(site['posted']), **({'more_waiting': held} if held else {})}
    if method == 'POST' and path.endswith('/run-result'):
        pid = path.split('/')[-2]
        site['posted'].append(pid)
        site['waiting'].remove(pid)
        return 201, {'ok': True}
    raise AssertionError((method, path))


runner.http = http
runner.check = lambda code, *a, **k: {'language': 'lean', 'result': 'passed', 'reason': 'build passed', 'toolchain': KEY}

runner.loop(False, 70)
assert len(site['posted']) == 43 and site['waiting'] == [], (len(site['posted']), site['waiting'][:3])
assert site['calls'] == 3, site['calls']
assert len(set(site['posted'])) == 43, 'no job is built twice'
print('  ok one run builds all 43 waiting jobs, asking the site three times (18 + 18 + 7)')

site.update(waiting=[f'mwmax{n:03d}-aaaaaa' for n in range(43)], calls=0, posted=[])
runner.loop(False, 30)
assert len(site['posted']) == 30 and site['calls'] == 2, (len(site['posted']), site['calls'])
print('  ok --max still caps the run (30 of 43, two answers)')

site.update(waiting=[f'mwdry{n:03d}-aaaaaa' for n in range(43)], calls=0, posted=[])
runner.loop(True, 70)
assert site['calls'] == 1 and site['posted'] == [], site['calls']
print('  ok a dry run asks once: it posts nothing, so the site would send the same jobs again')

site.update(waiting=[f'mwtim{n:03d}-aaaaaa' for n in range(43)], calls=0, posted=[])
runner.RUN_START_BUDGET = -1
runner.loop(False, 70)
assert len(site['posted']) == 18 and site['calls'] == 1, (len(site['posted']), site['calls'])
print('  ok past the time budget it doesn\'t ask again: the next run takes the rest')
print('keep fetching: all passed')
