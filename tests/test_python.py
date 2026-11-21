#!/usr/bin/env python3
"""Checks of the runner's Python mode (site build 1117o), without Docker: RUNNER_EXEC=local runs python3 directly.
Only for code you wrote yourself; the real runs are sandboxed.   python3 tests/test_python.py"""
import hashlib, json, os, sys, tempfile
tmp = tempfile.mkdtemp()
json.dump({'python-3.12-flint': {'bin': os.path.dirname(sys.executable), 'lean_path': []}}, open(os.path.join(tmp, 'local.json'), 'w'))
os.environ.update(RUNNER_EXEC='local', RUNNER_LOCAL=os.path.join(tmp, 'local.json'))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner
text = '1 2 3\n4 5'
data = [{'post_id': 'mwdata-000001', 'sha256': hashlib.sha256(text.encode()).hexdigest(), 'text': text}]
code = 'rows = DATA["mwdata-000001"].split()\nprint(len(rows))\nprint(sum(int(x) for x in rows))\n'
cases = [
    (runner.check_python(code, '5\n15', data), 'passed', True),
    (runner.check_python(code, '5  \n15\n\n', data), 'passed', True),       # trailing spaces and blank lines aside
    (runner.check_python(code, '5\n16', data), 'passed', False),
    (runner.check_python(code, '5\n15', [dict(data[0], sha256='0' * 64)]), 'refused', None),
    (runner.check_python('DATA["mwdata-000001"] = "x"\n', '', data), 'failed', None),  # the data is read-only
    (runner.check_python('raise SystemExit(3)\n', ''), 'failed', None),
]
for rec, result, matched in cases:
    assert rec['result'] == result, rec
    if matched is not None: assert rec.get('matched') is matched, rec
    assert rec['code_sha256'] and rec['language'] == 'python'
assert all(c[0].get('peak_memory_mb', 0) > 0 for c in cases if c[1] != 'refused'), 'peak memory is reported'
assert cases[0][0]['data'] == [{'post_id': 'mwdata-000001', 'sha256': data[0]['sha256']}]
print(f'python mode: {len(cases)} cases passed')
