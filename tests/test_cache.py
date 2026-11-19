"""Compiled imports kept between runs, and the per-table cap (site build 1118d). No Docker, no network.
    python3 tests/test_cache.py"""
import os, sys, tempfile
d = tempfile.mkdtemp()
os.environ['OLEAN_CACHE_DIR'] = d
os.environ['OLEAN_CACHE_LIMIT_MB'] = '1'
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'runner'))
import runner

ok = 0
sha = 'a' * 64
good = f'lean-4.35.0-mathlib-56a00585-{sha}-P_mwlx_t5cbl7.olean'
for name, size in [(good, 600 * 1024), (f'lean-4.35.0-{"b" * 64}-D_mwly_abc.olean', 600 * 1024), ('stray.txt', 10), ('lean-x-short-P_a.olean', 10)]:
    with open(os.path.join(d, name), 'wb') as f: f.write(b'0' * size)
os.utime(os.path.join(d, good), (1, 1))  # used longest ago
assert runner.load_cache() == 2
assert runner.OLEAN_CACHE[('lean-4.35.0-mathlib-56a00585', 'LongTable.P_mwlx_t5cbl7', sha)] == os.path.join(d, good)
ok += 1; print('  ok a run finds the modules earlier runs left, by image key, module and code hash; other files are ignored')
runner.prune_cache()
assert not os.path.exists(os.path.join(d, good)) and os.path.exists(os.path.join(d, f'lean-4.35.0-{"b" * 64}-D_mwly_abc.olean'))
ok += 1; print('  ok over the size limit, the module used longest ago goes first')
os.environ['RUNNER_DAILY_CAP'] = '600'; os.environ['RUNNER_TABLE_CAP'] = '200'
assert runner.table_cap() == 200
del os.environ['RUNNER_TABLE_CAP']
assert runner.table_cap() == 600
ok += 1; print('  ok the per-table cap is RUNNER_TABLE_CAP, or the daily cap without it')
print(f'cache: {ok} passed')
