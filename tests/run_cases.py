"""Run the hostile and ordinary test files through runner.check and compare each with tests/expected.json."""
import json, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'runner'))
import runner

HERE = os.path.dirname(os.path.abspath(__file__))
expected = json.load(open(os.path.join(HERE, 'expected.json')))
only = sys.argv[1:]
local = os.environ.get('RUNNER_EXEC', 'docker') == 'local'
have_mathlib = os.environ.get('RUNNER_HAS_MATHLIB') == '1'
fails = 0
for name, want in expected.items():
    if only and name not in only: continue
    if want.get('docker_only') and local: print(f'skip  {name} (sandbox test: runs under docker only)'); continue
    if want.get('mathlib_only') and not have_mathlib: print(f'skip  {name} (needs the Mathlib image)'); continue
    code = open(os.path.join(HERE, 'cases', want.get('file', name))).read()
    if want.get('toolchain') and not code.lstrip().startswith('-- Lean'):
        code = f"-- Lean {want['toolchain']}\n" + code
    elif want.get('toolchain'):
        code = f"-- Lean {want['toolchain']}\n" + code.split('\n', 1)[1]
    runner.BUILD_SECONDS = want.get('build_seconds', 1200)
    imports = []
    for imp in want.get('imports', []):
        icode = open(os.path.join(HERE, 'cases', imp['file'])).read()
        sha = runner.hashlib.sha256(icode.encode('utf-8')).hexdigest()
        if imp.get('tamper'): icode += '\n-- changed after it was built\n'
        imports.append({'post_id': imp['post_id'], 'module': 'LongTable.P_' + imp['post_id'].replace('-', '_'), 'code': icode, 'code_sha256': sha,
                        'toolchain_requested': imp.get('toolchain'), 'mathlib': imp.get('mathlib')})
    rec = runner.check(code, want.get('post_toolchain'), want.get('post_mathlib'), imports=imports)
    ok = rec['result'] == want['result'] and all(s in (rec.get('reason', '') + ' ' + rec.get('output_excerpt', '')) for s in want.get('reason_has', []))
    # Site build 1201z: each theorem's non-vacuity, when the case names it.
    if want.get('nonvacuity'): ok = ok and {t['name']: (t.get('nonvacuity') or {}).get('result') for t in rec.get('theorems', [])} == want['nonvacuity']
    fails += not ok
    print(f"{'ok   ' if ok else 'FAIL '} {name}: {rec['result']} - {rec.get('reason', '')}")
    if not ok or os.environ.get('VERBOSE'): print(json.dumps(rec, indent=1, ensure_ascii=False)[:3000])
print(f'{fails} failing')
sys.exit(1 if fails else 0)
