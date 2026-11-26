"""The runner tries a site request again when the site is briefly unavailable (503 with Retry-After, 502, a dropped
connection), and not when the site refuses it (403, 400). Uses a local server; no network.
    python3 tests/test_http_retry.py"""
import http.server, json, os, sys, threading
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'runner'))
import runner

plan = []
seen = []
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def handle_one(self):
        seen.append(self.command)
        code, extra = plan.pop(0) if plan else (200, {})
        if code == 'drop': self.close_connection = True; self.wfile.flush(); self.connection.close(); return
        body = json.dumps({'code': code}).encode()
        self.send_response(code)
        for k, v in extra.items(): self.send_header(k, v)
        self.send_header('content-type', 'application/json'); self.send_header('content-length', str(len(body))); self.end_headers()
        self.wfile.write(body)
    do_GET = do_POST = handle_one

srv = http.server.ThreadingHTTPServer(('127.0.0.1', 0), H)
threading.Thread(target=srv.serve_forever, daemon=True).start()
runner.SITE = f'http://127.0.0.1:{srv.server_address[1]}'
slept = []
runner.time.sleep = lambda s: slept.append(s)
ok = 0

plan[:] = [(503, {'retry-after': '5'}), (502, {}), (200, {})]; seen.clear(); slept.clear()
st, j = runner.http('POST', '/api/work/x/y/run-result', {'a': 1}, 'tok')
assert st == 200 and len(seen) == 3 and slept == [5, 15], (st, seen, slept); ok += 1; print('  ok 503 then 502 then 200: tried three times, waiting Retry-After then the next wait')

plan[:] = [(403, {})]; seen.clear(); slept.clear()
st, j = runner.http('POST', '/api/work/x/y/run-result', {'a': 1}, 'tok')
assert st == 403 and len(seen) == 1 and not slept; ok += 1; print('  ok a refusal (403) is not tried again')

plan[:] = [(503, {})] * 5; seen.clear(); slept.clear()
st, j = runner.http('GET', '/api/work', None, None)
assert st == 503 and len(seen) == 5 and slept == runner.RETRY_WAITS; ok += 1; print('  ok five 503s: gives up after the last wait, with the 503')

plan[:] = [('drop', {}), (200, {})]; seen.clear(); slept.clear()
st, j = runner.http('GET', '/api/work', None, None)
assert st == 200 and len(slept) == 1, (st, slept); ok += 1; print('  ok a dropped connection is tried again')

# A request that waits longer than its timeout is tried again; the pending list gets PENDING_TIMEOUT (26 Nov 2026).
class Slow(H):
    def handle_one(self):
        seen.append(self.command)
        if plan and plan[0] == 'slow': plan.pop(0); threading.Event().wait(1.5)  # time.sleep is stubbed above
        body = b'{"pending": []}'
        self.send_response(200); self.send_header('content-type', 'application/json'); self.send_header('content-length', str(len(body))); self.end_headers()
        self.wfile.write(body)
    do_GET = do_POST = handle_one
srv2 = http.server.ThreadingHTTPServer(('127.0.0.1', 0), Slow)
threading.Thread(target=srv2.serve_forever, daemon=True).start()
runner.SITE = f'http://127.0.0.1:{srv2.server_address[1]}'
plan[:] = ['slow']; seen.clear(); slept.clear()
st, j = runner.http('GET', '/api/work/x?runner_pending=1', None, None, timeout=0.5)
assert st == 200 and len(seen) == 2 and len(slept) == 1, (st, seen, slept); ok += 1; print('  ok a timed-out request is tried again')
plan[:] = ['slow']; seen.clear(); slept.clear()
st, j = runner.http('GET', '/api/work/x?runner_pending=1', None, None, timeout=5)
assert st == 200 and len(seen) == 1 and not slept, (st, seen, slept); ok += 1; print('  ok a longer timeout waits for a slow answer')
assert runner.PENDING_TIMEOUT >= 180 and runner.HTTP_TIMEOUT == 60; ok += 1; print('  ok the pending list gets three minutes, other requests one')
srv2.shutdown()

srv.shutdown()
print(f'http retry: {ok} passed')
