#!/usr/bin/env python3
"""Audit companions (site build 1225d): the imports report's "imported_audit" (theorems of a directly imported post
that this file witnesses or applies to a concrete case) is parsed strictly and passed on with the result.
The fixture is the real output of lean/ReportImports.lean (Lean 4.35.0) on a test post and its companion:
  LongTable/P_aaaaaa_bbbbbb.lean:  le_succ_of (n m) (h : n ≤ m), pos_mul (a b) (ha) (hb), untouched (n) (h : n = n)
  Main.lean (imports it):          le_succ_of_nonvacuous : ∃ n m : Nat, n ≤ m;  le_succ_example;  pos_mul_example
No Docker, no Lean.   python3 tests/test_companion.py"""
import json, os, sys, tempfile
os.environ['OLEAN_CACHE_DIR'] = tempfile.mkdtemp()
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner
passed = 0
def ok(m):
    global passed; passed += 1; print('  ok', m)

here = os.path.dirname(os.path.abspath(__file__))
rep = runner.parse_report(open(os.path.join(here, 'fixtures', 'report_imports_companion.txt')).read(), 'axioms')
aud = {a['name']: a for a in rep['imported_audit']}
assert set(aud) == {'le_succ_of', 'pos_mul'}, aud
assert aud['le_succ_of']['nonvacuity'] == {'result': 'witnessed', 'hypotheses': 1, 'witness': 'le_succ_of_nonvacuous'}
assert aud['le_succ_of']['instances'] == ['le_succ_example'] and aud['le_succ_of']['module'] == 'LongTable.P_aaaaaa_bbbbbb'
assert aud['pos_mul']['nonvacuity']['result'] == 'unwitnessed' and aud['pos_mul']['instances'] == ['pos_mul_example']
ok('the real report: le_succ_of witnessed and applied, pos_mul applied, untouched not listed')

bad = json.dumps({'theorems': [], 'declared_axioms': [], 'imported_audit': [
    {'module': 'Mathlib.Foo', 'name': 'x', 'instances': ['a']},
    {'module': 'LongTable.P_aaaaaa_bbbbbb', 'name': 'y', 'instances': [], 'nonvacuity': {'result': 'unwitnessed'}},
    {'module': 'LongTable.P_aaaaaa_bbbbbb', 'name': 'z w', 'instances': ['q']},
    {'module': 'LongTable.P_aaaaaa_bbbbbb', 'name': 'v', 'instances': ['bad name']},
    'junk']})
assert 'imported_audit' not in runner.parse_report(bad, 'axioms')
assert 'imported_audit' not in runner.parse_report(json.dumps({'theorems': [], 'declared_axioms': [], 'imported_audit': 'x'}), 'axioms')
assert 'imported_audit' not in runner.parse_report(json.dumps({'theorems': [], 'declared_axioms': []}), 'axioms')
ok('malformed entries, modules outside LongTable, and entries with neither witness nor instance are dropped')
print(f'test_companion: {passed} passed')
