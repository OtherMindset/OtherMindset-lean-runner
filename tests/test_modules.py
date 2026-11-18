#!/usr/bin/env python3
"""Checks of the modules the runner writes for data posts and of its import cache keys (site build 1117t), without
Lean.   python3 tests/test_modules.py"""
import hashlib, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner
assert runner.lean_string('a"b\\c\nd\te\x01') == '"a\\"b\\\\c\\nd\\te\\x01"'
text = '0 1 0 1\n1 1 0 0\n"quoted" and \\ back'
d = {'post_id': 'mwab12-cd34ef', 'sha256': hashlib.sha256(text.encode()).hexdigest(), 'text': text}
m = runner.data_module(d)
assert m['module'] == 'LongTable.D_mwab12_cd34ef' and m['generated']
assert runner.MODULE_RE.match(m['module']) and runner.MODULE_RE.match('LongTable.P_mwab12_cd34ef')
assert m['code_sha256'] == hashlib.sha256(m['code'].encode()).hexdigest()
assert runner.lean_string(text) in m['code'] and 'def data : String' in m['code']
# A posted import may not pose as a generated data module.
calls = []
done = lambda result, reason='', **k: calls.append((result, reason)) or {'result': result}
r = runner.build_imports('lean-4.35.0-mathlib-56a00585', [{'post_id': 'mwab12-cd34ef', 'module': 'LongTable.D_mwab12_cd34ef', 'code': 'x', 'code_sha256': hashlib.sha256(b'x').hexdigest()}], runner.tempfile.mkdtemp(), done)
assert r['result'] == 'refused' and 'unexpected module' in calls[0][1]
print('modules: 6 checks passed')
