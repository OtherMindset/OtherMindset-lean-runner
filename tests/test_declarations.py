#!/usr/bin/env python3
"""Site build 1217a (the coordinating session's handoff of 17 Dec 2026, items B1, A2 and C1): the report's
declarations with their kinds, and each theorem's statement closure and library constants, parsed strictly.
report_1217a.json is the axioms report of lean/ReportImports.lean (Lean 4.35.0) on a two-file example: a post's
module (R7: nR, structure Cell, Cell.size) and a file importing it (R8: class Small, an instance, twice, big,
inductive Color, theorems main and plain).   python3 tests/test_declarations.py"""
import json, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner
line = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'report_1217a.json')).read().strip()
r = runner.parse_report(line, 'axioms')
kinds = {d['name']: d['kind'] for d in r['declarations']}
assert kinds == {'R8.Small': 'class', 'R8.big': 'definition', 'R8.twice': 'definition', 'R8.main': 'theorem',
                 'R8.instSmallNat': 'instance', 'R8.plain': 'theorem', 'R8.Color': 'inductive'}, kinds
main = next(t for t in r['theorems'] if t['name'] == 'R8.main')
closure = {(c['name'], c['module']) for c in main['statement_closure']}
assert closure == {('R7.Cell.size', 'LongTable.P_aaaaaa_bbbbbb'), ('R7.Cell', 'LongTable.P_aaaaaa_bbbbbb'), ('R8.big', 'Main'),
                   ('R8.instSmallNat', 'Main'), ('R7.nR', 'LongTable.P_aaaaaa_bbbbbb'), ('R8.Small', 'Main'), ('R8.twice', 'Main')}, closure
assert {'Nat', 'HMul.hMul', 'LT.lt'} <= {c['name'] for c in main['library_constants']}
assert all(c['module'].startswith('Init') for c in main['library_constants'])
# Strict: a bad kind, a table module that is neither Main nor a post's module, a name with spaces are dropped.
j = json.loads(line)
j['declarations'].append({'name': 'X.y', 'kind': 'macro'}); j['declarations'].append({'name': 'bad name', 'kind': 'theorem'})
j['theorems'][0]['statement_closure'].append({'name': 'Z.z', 'module': 'Mathlib.Order.Basic'})
j['theorems'][0]['library_constants'].append({'name': 'W.w', 'module': 'not a module'})
r2 = runner.parse_report(json.dumps(j), 'axioms')
assert len(r2['declarations']) == 7
assert not any(c['name'] == 'Z.z' for c in r2['theorems'][0]['statement_closure'])
assert not any(c['name'] == 'W.w' for c in r2['theorems'][0]['library_constants'])
# An older report (no declarations, no closure) still parses, without the new fields.
for t in j['theorems']: t.pop('statement_closure'); t.pop('library_constants')
j.pop('declarations')
r3 = runner.parse_report(json.dumps(j), 'axioms')
assert 'declarations' not in r3 and 'statement_closure' not in r3['theorems'][0]
# The record's closures stay within CLOSURE_TOTAL entries.
big = [{'name': f't{k}', 'statement_closure': [{'name': f'a{i}', 'module': 'Main'} for i in range(300)], 'library_constants': [{'name': 'Nat', 'module': 'Init.Prelude'}] * 150} for k in range(40)]
runner.trim_closures(big)
assert sum(len(t['statement_closure']) + len(t['library_constants']) for t in big) == runner.CLOSURE_TOTAL
assert len(big[0]['statement_closure']) == 300 and big[-1]['statement_closure'] == []
print('declarations: 11 checks passed')
