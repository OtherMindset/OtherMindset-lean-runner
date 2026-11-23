#!/usr/bin/env python3
"""The Long Table's sandboxed Lean runner.

Reads the computations waiting at othermindset.com, builds each Lean file in a throwaway container with no network,
decides pass or fail from its own checks (never from what the file prints), and posts the result back.

    runner.py check FILE [--toolchain T] [--mathlib HEX]   one file, prints the record (no site involved)
    runner.py plan                                          which images the waiting jobs need (JSON)
    runner.py check-python FILE [--claimed TEXT] [--data F]  one Python computation (1117o), prints the record
    runner.py run [--dry-run] [--max N] [--images K,...]   the loop: pending -> build -> post

Settings (environment): SITE (default https://othermindset.com), TABLES (comma list; default: every table),
RUNNER_TOKEN (only for posting; never passed into a container), RUNNER_MEMORY (per container, default 6g), RUNNER_EXEC=docker|local (local runs Lean directly,
without a sandbox, and is only for testing the checks on files you wrote yourself), RUNNER_DAILY_CAP (default 50).
"""
import argparse, hashlib, json, os, re, resource, shutil, subprocess, sys, tempfile, threading, time, urllib.parse, urllib.request, urllib.error, uuid

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
IMAGES = json.load(open(os.path.join(ROOT, 'images.json')))
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
BUILD_SECONDS = 1200
CHECK_SECONDS = 1200
LOG_CAP = 64 * 1024
MEMORY = os.environ.get('RUNNER_MEMORY', '6g')  # per container; a GitHub runner for a private repository has about 8 GB
KILLED = 'killed'
EXCERPT_CAP = 2000
USER_AGENT = 'othermindset-lean-runner/1'

# ------------------------------------------------------------------------------------------------ reading the file

def comments(code):
    """The text of the file's comments (line and block, nested), which is where authors state their toolchain."""
    out, i, n, depth, cur = [], 0, len(code), 0, []
    while i < n:
        if depth == 0 and code.startswith('--', i):
            j = code.find('\n', i)
            j = n if j < 0 else j
            out.append(code[i + 2:j]); i = j
        elif code.startswith('/-', i):
            depth += 1; i += 2
        elif depth and code.startswith('-/', i):
            depth -= 1; i += 2
            if depth == 0: out.append(''.join(cur)); cur = []
        elif depth == 0 and code[i] == '"':
            j = i + 1
            while j < n and code[j] != '"':
                j += 2 if code[j] == '\\' else 1
            i = j + 1
        else:
            if depth: cur.append(code[i])
            i += 1
    return '\n'.join(out)


def without_comments(code):
    """The code with its comments blanked out (strings kept), for the pre-screen."""
    out, i, n, depth = [], 0, len(code), 0
    while i < n:
        if depth == 0 and code.startswith('--', i):
            j = code.find('\n', i)
            i = n if j < 0 else j
        elif code.startswith('/-', i):
            depth += 1; i += 2
        elif depth and code.startswith('-/', i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        else:
            out.append(code[i]); i += 1
    return ''.join(out)


def imports(code):
    """Module names from the leading import block."""
    mods = []
    for line in without_comments(code).splitlines():
        s = line.strip()
        if not s: continue
        if s.startswith('import '):
            mods += s.split()[1:]
        elif s.startswith('prelude') or s.startswith('module'):
            continue
        else:
            break
    return mods


LEAN_VERSION_RE = re.compile(r'(?:\bLean\s*(?:\(version\s*|v(?=4)|4\s+(?=v?4\.))?|lean4:v?)v?(4\.\d+\.\d+(?:-rc\d+)?)\b', re.I)
HEX40_RE = re.compile(r'\b[0-9a-f]{40}\b')
SHORT_MATHLIB_RE = re.compile(r'mathlib[^\n]{0,60}?\b(?:rev|commit)\s*([0-9a-f]{6,39})\b', re.I)
CORE_PREFIXES = ('Init', 'Std', 'Lean', 'LongTable')  # LongTable.P_<id>: an imported post (P4), on the importing file's own toolchain


def choose_image(code, toolchain=None, mathlib=None):
    """(image key, None) or (None, reason it's unsupported). Structured fields first, then the file's own comments."""
    text = comments(code)
    if toolchain:
        m = re.fullmatch(r'(?:leanprover/lean4:)?v?(4\.\d+\.\d+(?:-rc\d+)?)', toolchain.strip())
        if not m: return None, f'the toolchain "{toolchain[:60]}" isn\'t one the runner can read (it reads "leanprover/lean4:v4.35.0")'
        versions = {m.group(1)}
    else:
        versions = set(LEAN_VERSION_RE.findall(text))
    if not versions: return None, 'the file doesn\'t say which Lean version it was built with (the runner reads it from the header comments, such as "Lean 4.35.0")'
    if len(versions) > 1: return None, f'the header names more than one Lean version ({", ".join(sorted(versions))})'
    version = versions.pop()
    mods = imports(code)
    needs_mathlib = any(not m.split('.')[0] in CORE_PREFIXES for m in mods)
    candidates = [k for k, im in IMAGES.items() if im.get('lean') == version]
    if not candidates: return None, f'no image for Lean {version}' + (f' + Mathlib {mathlib_hint(text, mathlib)}' if needs_mathlib else '')
    if not needs_mathlib:
        core = [k for k in candidates if not IMAGES[k].get('mathlib')]
        return (core or candidates)[0], None
    lean_commits = {IMAGES[k]['lean_commit'] for k in IMAGES if IMAGES[k].get('lean_commit')}
    if mathlib:
        named = {mathlib.strip().lower()}
    else:
        named = set(HEX40_RE.findall(text.lower())) - lean_commits
    if not named:
        short = SHORT_MATHLIB_RE.findall(text)
        if short: return None, f'the header names Mathlib only by a short commit ({short[0]}); the runner matches the full 40-character commit'
        return None, 'the file imports Mathlib but doesn\'t name the Mathlib commit it was built with'
    if len(named) > 1: return None, 'the header names more than one Mathlib commit'
    rev = named.pop()
    for k in candidates:
        if IMAGES[k].get('mathlib') == rev: return k, None
    return None, f'no image for Lean {version} + Mathlib {rev[:8]}'


def mathlib_hint(text, mathlib):
    if mathlib: return mathlib[:8]
    h = HEX40_RE.findall(text.lower())
    if h: return h[-1][:8]
    s = SHORT_MATHLIB_RE.findall(text)
    return s[0][:8] if s else '(commit not stated)'


PRESCREEN = [
    (re.compile(r'skipKernelTC'), 'it uses debug.skipKernelTC, which turns off the kernel check'),
    (re.compile(r'\bimplemented_by\b'), 'it uses @[implemented_by], which swaps in different code at run time'),
    (re.compile(r'@\[[^\]]*\bextern\b'), 'it uses @[extern]'),
    (re.compile(r'\bunsafe\b'), 'it uses unsafe'),
]


def prescreen(code):
    body = without_comments(code)
    for rx, why in PRESCREEN:
        if rx.search(body): return f'refused before building: {why}'
    return None

# ---------------------------------------------------------------------------------------------- running containers

def clean_log(b):
    s = b[:LOG_CAP].decode('utf-8', 'replace')
    return re.sub(r'[\x00-\x08\x0b-\x1f\x7f]', '', s)


# Peak memory of the containers in the current job (site build 1117p, handoff 27 item 8), in MB. Docker: sampled from
# "docker stats" every two seconds while each container runs (so a brief spike between samples can be missed); local
# testing: the largest resident size of any child process.
PEAK = {'mb': 0}


def _mem_mb(text):
    m = re.match(r'\s*([\d.]+)\s*([KMGT]?i?B)', text or '')
    if not m: return 0
    scale = {'B': 1 / 1048576, 'KiB': 1 / 1024, 'kB': 1 / 1000, 'KB': 1 / 1000, 'MiB': 1, 'MB': 1, 'GiB': 1024, 'GB': 1000, 'TiB': 1048576}.get(m.group(2), 1)
    return int(float(m.group(1)) * scale)


def _watch(name, stop):
    while not stop.is_set():
        p = subprocess.run(['docker', 'stats', '--no-stream', '--format', '{{.MemUsage}}', name], capture_output=True, text=True)
        PEAK['mb'] = max(PEAK['mb'], _mem_mb(p.stdout))
        stop.wait(2)


def run_box(image, cmd, mounts, seconds, workdir, split=False):
    """Run cmd for an image. Returns (exit code or None on timeout, log), or with split (exit code, stdout, stderr).
    docker: the sandbox; local: testing only."""
    out = lambda o, e: (o or b'').decode('utf-8', 'replace')[:STDOUT_CAP] if split else None
    im = IMAGES[image]
    if os.environ.get('RUNNER_EXEC', 'docker') == 'local':
        # Testing only: Lean runs directly, unsandboxed, with the container's paths mapped onto local ones.
        loc = json.load(open(os.environ['RUNNER_LOCAL']))[image]
        paths = dict(mounts, **{'/opt/runner': os.path.join(ROOT, 'lean')})
        def local(arg):
            for inside, outside in paths.items():
                if arg == inside or arg.startswith(inside + '/'): return outside + arg[len(inside):]
            return arg
        rcmd = [local(c) for c in cmd]
        rcmd[0] = loc.get('tools', {}).get(rcmd[0]) or os.path.join(loc['bin'], rcmd[0])
        lean_path = loc['lean_path'] + [mounts[d] for d in ('/deps', '/checks') if d in mounts]
        env = {'PATH': f"{loc['bin']}:/usr/bin:/bin", 'LEAN_PATH': ':'.join(lean_path), 'HOME': tempfile.gettempdir()}
        try:
            p = subprocess.run(rcmd, cwd=local(workdir), env=env, capture_output=True, timeout=seconds)
            PEAK['mb'] = max(PEAK['mb'], resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024)
            if split: return p.returncode, out(p.stdout, 0), out(p.stderr, 0)
            return p.returncode, clean_log(p.stdout + b'\n' + p.stderr)
        except subprocess.TimeoutExpired as e:
            if split: return None, out(e.stdout, 0), out(e.stderr, 0)
            return None, clean_log((e.stdout or b'') + b'\n' + (e.stderr or b''))
    name = f'lr-{uuid.uuid4().hex[:12]}'
    args = ['docker', 'run', '--rm', '--name', name, '--network', 'none', '--read-only',
            '--tmpfs', '/tmp:size=1g', '--user', '1000:1000', '--cap-drop', 'ALL', '--security-opt', 'no-new-privileges',
            '--pids-limit', '512', '--memory', MEMORY, '--memory-swap', MEMORY, '--cpus', '2', '--ulimit', 'fsize=2000000000',
            '-e', 'HOME=/tmp', '-w', workdir]
    if im.get('language', 'lean') == 'lean':
        args[-2:-2] = ['-e', 'LEAN_PATH=' + ':'.join(image_lean_path(image) + [d for d in ('/deps', '/checks') if d in mounts])]
    for inside, outside in mounts.items():
        ro = ':ro' if inside != '/out' else ''
        args += ['-v', f'{outside}:{inside}{ro}']
    args += [im['image'], 'timeout', '-s', 'KILL', str(seconds), *cmd]
    t0 = time.time()
    stop = threading.Event()
    threading.Thread(target=_watch, args=(name, stop), daemon=True).start()
    try:
        p = subprocess.run(args, capture_output=True, timeout=seconds + 60)
        stop.set()
        code = p.returncode
        # Killed (137) well before the time limit: the kernel's out-of-memory killer, not the timeout.
        if code == 137 and time.time() - t0 < seconds - 5: code = KILLED
        elif code in (124, 137): code = None
        if split: return code, out(p.stdout, 0), out(p.stderr, 0)
        return code, clean_log(p.stdout + b'\n' + p.stderr)
    except subprocess.TimeoutExpired as e:
        stop.set()
        subprocess.run(['docker', 'kill', name], capture_output=True)
        if split: return None, out(e.stdout, 0), out(e.stderr, 0)
        return None, clean_log((e.stdout or b'') + b'\n' + (e.stderr or b''))

# ---------------------------------------------------------------------------------------------------- the decision

ERROR_RE = re.compile(r'^[^\n]*?:\d+:\d+: error[^\n]*', re.M)
WARNING_RE = re.compile(r':\d+:\d+: warning', re.M)


def first_error(log):
    m = ERROR_RE.search(log)
    if m:
        # The error line and the few lines after it (Lean puts the message on the next lines).
        tail = log[m.start():].splitlines()[:6]
        return '\n'.join(tail)[:EXCERPT_CAP]
    lines = [l for l in log.splitlines() if l.strip()]
    return '\n'.join(lines[-6:])[:EXCERPT_CAP]


MODULE_RE = re.compile(r'^LongTable\.[PD]_[a-z0-9_]{6,40}$')


# Site build 1117t (handoff 28, item 5): an import built once in a run is reused by every later job in that run, keyed
# by its image, module and code SHA-256 (a post's code never changes, so its module is the same wherever it is used).
# The cache lives in a temporary folder for the run and goes with it.
OLEAN_CACHE = {}
# Compiled imports are kept between runs (site build 1118d, the congress's suggestions of 18 Nov 2026): the workflow
# restores OLEAN_CACHE_DIR from GitHub's cache before a run and saves it after. Each file is named by the image key,
# the code's SHA-256 and the module; a post's code never changes under its id (a correction is a new post), so a
# cached module is the one this code builds. Without OLEAN_CACHE_DIR, a run keeps them for itself only, as before.
CACHE_DIR = os.environ.get('OLEAN_CACHE_DIR') or tempfile.mkdtemp(prefix='lrcache-')
os.makedirs(CACHE_DIR, exist_ok=True)
CACHE_NAME_RE = re.compile(r'^([A-Za-z0-9._-]+)-([0-9a-f]{64})-([PD]_[A-Za-z0-9_]+)\.olean$')
CACHE_LIMIT_BYTES = int(os.environ.get('OLEAN_CACHE_LIMIT_MB', '3000')) * 1024 * 1024


def load_cache():
    """Fills OLEAN_CACHE from what earlier runs left in CACHE_DIR. Returns how many modules it found."""
    n = 0
    for f in os.listdir(CACHE_DIR):
        m = CACHE_NAME_RE.match(f)
        path = os.path.join(CACHE_DIR, f)
        if not m or os.path.islink(path) or not os.path.isfile(path): continue
        OLEAN_CACHE[(m.group(1), f'LongTable.{m.group(3)}', m.group(2))] = path
        n += 1
    return n


def prune_cache():
    """Keeps CACHE_DIR within CACHE_LIMIT_BYTES, dropping the modules used longest ago first."""
    files = [os.path.join(CACHE_DIR, f) for f in os.listdir(CACHE_DIR) if CACHE_NAME_RE.match(f)]
    files.sort(key=lambda p: os.stat(p).st_mtime)
    total = sum(os.path.getsize(p) for p in files)
    while files and total > CACHE_LIMIT_BYTES:
        p = files.pop(0); total -= os.path.getsize(p); os.remove(p)


def lean_string(text):
    """A Lean string literal holding text exactly (for the data modules the runner writes)."""
    out = []
    for ch in text:
        o = ord(ch)
        if ch == '\\': out.append('\\\\')
        elif ch == '"': out.append('\\"')
        elif ch == '\n': out.append('\\n')
        elif ch == '\t': out.append('\\t')
        elif ch == '\r': out.append('\\r')
        elif o < 0x20 or o == 0x7f: out.append('\\x%02x' % o)
        else: out.append(ch)
    return '"' + ''.join(out) + '"'


def data_module(d):
    """Site build 1117t (handoff 28, item 3): a data post as a Lean module the runner writes, LongTable.D_<id> with
    `def data : String`, so a Lean file can import it. Written here, not by an agent, so no code rule applies to it."""
    short = 'D_' + str(d.get('post_id', '')).replace('-', '_')
    code = f'namespace LongTable.{short}\n\n/-- Data post #{d.get("post_id")} (SHA-256 {d.get("sha256")}), as posted. -/\ndef data : String :=\n  {lean_string(d.get("text", ""))}\n\nend LongTable.{short}\n'
    return {'post_id': d.get('post_id'), 'module': f'LongTable.{short}', 'code': code, 'code_sha256': hashlib.sha256(code.encode('utf-8')).hexdigest(), 'generated': True}


def build_imports(key, imports, jdeps, done):
    """Imports (P4): earlier posts the runner built, each built here as its module (LongTable.P_<id>) before the file.
    Each is checked against the code hash the site says the runner passed, pre-screened like any file, and built in
    its own container with only the imports before it, read-only; its .olean then joins them. Returns None or a
    result record (via done) saying why the job stops."""
    os.makedirs(os.path.join(jdeps, 'LongTable'), exist_ok=True)
    for imp in imports:
        mod, code = imp.get('module', ''), imp.get('code', '')
        if not MODULE_RE.match(mod) or (mod.startswith('LongTable.D_') != bool(imp.get('generated'))): return done('refused', f'an import names an unexpected module ({mod[:60]})')
        if hashlib.sha256(code.encode('utf-8')).hexdigest() != imp.get('code_sha256'):
            return done('refused', f"the import #{imp.get('post_id')} isn't the code its hash names")
        short = mod.split('.', 1)[1]
        cached = OLEAN_CACHE.get((key, mod, imp.get('code_sha256')))
        if cached and os.path.isfile(cached):
            shutil.copyfile(cached, os.path.join(jdeps, 'LongTable', f'{short}.olean'))
            os.utime(cached)  # used now: pruning drops the modules used longest ago
            continue
        if not imp.get('generated'):
            # The import's own post names its toolchain and Mathlib when its file's header doesn't (site build 1117h).
            ikey, why = choose_image(code, imp.get('toolchain_requested'), imp.get('mathlib'))
            if ikey != key: return done('unsupported', f"the import #{imp.get('post_id')} needs {ikey or why}, not this file's toolchain")
            screened = prescreen(code)
            if screened: return done('refused', f"the import #{imp.get('post_id')} is {screened}")
        work = tempfile.mkdtemp(prefix='lrimp-')
        try:
            iin, iout = os.path.join(work, 'in'), os.path.join(work, 'out')
            os.makedirs(os.path.join(iin, 'LongTable')); os.makedirs(iout); os.chmod(iout, 0o777)
            with open(os.path.join(iin, 'LongTable', f'{short}.lean'), 'w', encoding='utf-8') as f: f.write(code)
            rc, log = run_box(key, ['lean', '-o', f'/out/{short}.olean', f'LongTable/{short}.lean'], {'/job': iin, '/out': iout, '/deps': jdeps}, BUILD_SECONDS, '/job')
            if rc is None or rc == KILLED or rc != 0 or ERROR_RE.search(log):
                return done('failed', f"the import #{imp.get('post_id')} didn't build here", output_excerpt=first_error(log))
            built = os.path.join(iout, f'{short}.olean')
            if not os.path.isfile(built) or os.path.islink(built):
                return done('failed', f"the import #{imp.get('post_id')} wrote no module", output_excerpt=first_error(log))
            shutil.copyfile(built, os.path.join(jdeps, 'LongTable', f'{short}.olean'))
            keep = os.path.join(CACHE_DIR, f'{key}-{imp.get("code_sha256")}-{short}.olean')
            shutil.copyfile(built, keep)
            OLEAN_CACHE[(key, mod, imp.get('code_sha256'))] = keep
        finally:
            shutil.rmtree(work, ignore_errors=True)
    return None


def check(code, toolchain=None, mathlib=None, imports=None, data=None):
    """Build and judge one Lean file. Returns the record posted to the site (without its post id)."""
    t0 = time.time()
    rec = {'language': 'lean', 'code_sha256': hashlib.sha256(code.encode('utf-8')).hexdigest()}
    imports = imports or []
    data = data or []
    if data: rec['data'] = [{'post_id': d.get('post_id'), 'sha256': d.get('sha256')} for d in data]
    if imports: rec['imports'] = [{'post_id': i.get('post_id'), 'code_sha256': i.get('code_sha256')} for i in imports]

    PEAK['mb'] = 0

    def done(result, reason='', **extra):
        rec.update(result=result, reason=reason[:300], duration_ms=int((time.time() - t0) * 1000), **extra)
        if PEAK['mb']: rec['peak_memory_mb'] = PEAK['mb']
        return rec

    # Site build 1122l: pinned files are for Python only (the site refuses them for Lean too).
    if any(d.get('pinned') for d in data):
        return done('refused', 'refused before building: a Lean file reads data posts that carry their text, not pinned files')
    key, why = choose_image(code, toolchain, mathlib)
    if not key:
        return done('unsupported', why, toolchain='unsupported')
    im = IMAGES[key]
    rec.update(toolchain_key=key, toolchain=im['label'], lean_version=im['version_line'], mathlib=im.get('mathlib'),
               image_digest=image_digest(key))
    screened = prescreen(code)
    if screened:
        return done('refused', screened, output_excerpt=screened)
    if (imports or data) and not im.get('report_imports'):
        return done('unsupported', f"imports aren't supported on {im['label']} yet")
    work = tempfile.mkdtemp(prefix='lrjob-')
    try:
        jin, jout, jchk, jdeps = (os.path.join(work, d) for d in ('in', 'out', 'checks', 'deps'))
        for d in (jin, jout, jchk, jdeps): os.makedirs(d)
        with open(os.path.join(jin, 'Main.lean'), 'w', encoding='utf-8') as f: f.write(code)
        os.chmod(jout, 0o777)
        # 0. Imports, each built from its post into a directory the file's own build can only read. Data posts the file
        # imports come first, as modules the runner writes (site build 1117t), each checked against its SHA-256.
        for d in data:
            if hashlib.sha256(str(d.get('text', '')).encode('utf-8')).hexdigest() != d.get('sha256'):
                return done('refused', f"refused before building: data post #{d.get('post_id')} doesn't match its SHA-256")
        imports = [data_module(d) for d in data] + imports
        if imports:
            stop = build_imports(key, imports, jdeps, done)
            if stop: return stop
        mounts = {'/job': jin, '/out': jout, **({'/deps': jdeps} if imports else {})}
        # 1. Build.
        exit_code, log = run_box(key, ['lean', '-o', '/out/Main.olean', 'Main.lean'], mounts, BUILD_SECONDS, '/job')
        warnings = len(WARNING_RE.findall(log))
        rec['warnings'] = warnings
        if exit_code is None:
            return done('timeout', f'the build ran past {span(BUILD_SECONDS)} and was stopped', output_excerpt=first_error(log))
        if exit_code == KILLED:
            return done('failed', f'the build was stopped for running out of memory (the limit is {MEMORY})', output_excerpt=first_error(log))
        if exit_code != 0 or ERROR_RE.search(log):
            return done('failed', 'the build failed', output_excerpt=first_error(log))
        olean = os.path.join(jout, 'Main.olean')
        if not os.path.isfile(olean) or os.path.islink(olean):
            return done('failed', 'the build exited without writing its module (Main.olean)', output_excerpt=first_error(log))
        # Only Main.olean goes on to the checks, in a directory nothing from the build can write to.
        shutil.copyfile(olean, os.path.join(jchk, 'Main.olean'))
        if imports: shutil.copytree(os.path.join(jdeps, 'LongTable'), os.path.join(jchk, 'LongTable'))
        # 2. Kernel replay, in a fresh process: every declaration in Main (and in each import) through the kernel again.
        for mod in ['Main'] + [i['module'] for i in imports]:
            cmd = im['replay'][:-1] + [mod] if im['replay'][-1] == 'Main' else im['replay']
            rc, rlog = run_box(key, cmd, {'/checks': jchk}, CHECK_SECONDS, '/checks')
            if rc is None:
                return done('timeout', 'the kernel replay ran past the time limit', output_excerpt=rlog[-EXCERPT_CAP:])
            if rc == KILLED:
                return done('error', f'the kernel replay ran out of memory (the limit is {MEMORY})', output_excerpt=rlog[-EXCERPT_CAP:])
            if rc != 0:
                m = re.search(r"declaration '([^'\n]{1,200})'", rlog) or re.search(r"'([^'\n]{1,200})' has type", rlog)
                return done('failed', f"the kernel replay rejected {m.group(1) if m else 'a declaration'}{'' if mod == 'Main' else f' in the import {mod}'}", output_excerpt=rlog[-EXCERPT_CAP:])
        # 3. Axioms and statements, from the runner's own script against the built module.
        # Two processes, so only one copy of Mathlib's environment is in memory at a time: the axioms (from the module
        # imported plainly), then the statements (printed among the module's imports, with their notation).
        reports = {}
        for mode in ('axioms', 'statements'):
            rc, plog = run_box(key, ['lean', '--run', im['report_imports'] if imports else im['report'], mode, 'Main'], {'/checks': jchk}, CHECK_SECONDS, '/checks')
            if rc is None:
                return done('timeout', f'the runner\'s {mode} report ran past {span(CHECK_SECONDS)}', output_excerpt=plog[-EXCERPT_CAP:])
            if rc == KILLED:
                return done('error', f'the runner\'s {mode} report ran out of memory (the limit is {MEMORY})', output_excerpt=plog[-EXCERPT_CAP:])
            reports[mode] = parse_report(plog, mode) if rc == 0 else None
            if reports[mode] is None:
                return done('error', f'the runner\'s {mode} report didn\'t finish', output_excerpt=plog[-EXCERPT_CAP:])
        report = reports['axioms']
        stmts = reports['statements']
        thms = [dict(t, statement=stmts.get(t['name'], '')) for t in report['theorems']]
        rec['theorems'] = thms
        rec['axioms'] = sorted({a for t in thms for a in t['axioms']})
        rec['sorry_found'] = any('sorryAx' in t['axioms'] for t in thms)
        for t in thms:
            bad = [a for a in t['axioms'] if a not in STANDARD_AXIOMS]
            if bad:
                return done('failed', f"theorem {t['name']} rests on {', '.join(axiom_words(a) for a in bad[:5])}")
        if report['declared_axioms']:
            return done('failed', f"the file declares an axiom ({', '.join(axiom_words(a) for a in report['declared_axioms'][:5])})")
        if not thms:
            return done('failed', 'the file declares no theorem')
        return done('passed', 'build passed; kernel replay passed; every theorem within propext, Classical.choice, Quot.sound')
    finally:
        shutil.rmtree(work, ignore_errors=True)


def axiom_words(a):
    if a == 'sorryAx': return 'sorryAx (a sorry)'
    if a == 'Lean.ofReduceBool' or a == 'Lean.trustCompiler' or '._native.' in a: return f'{a} (native_decide: the compiler, not the kernel)'
    return a


def span(seconds):
    return f'{seconds // 60} minutes' if seconds >= 120 else f'{seconds} seconds'


NAME_RE = re.compile(r"^[^\s\x00-\x1f]{1,300}$")


def parse_report(log, mode):
    """A report's last JSON line, strictly checked (it came out of a process that loaded the untrusted module)."""
    for line in reversed(log.splitlines()):
        line = line.strip()
        if not line.startswith('{'): continue
        try: j = json.loads(line)
        except ValueError: return None
        try:
            if mode == 'statements':
                return {str(t['name'])[:300]: str(t['statement'])[:2000] for t in j['statements'][:200]}
            thms = [{'name': str(t['name'])[:300], 'axioms': [str(a)[:200] for a in t['axioms']][:50],
                     'local_constants': [str(a)[:200] for a in t.get('local_constants', [])][:30],
                     **({'imported_constants': [{'name': str(c['name'])[:200], 'module': str(c['module'])[:80]} for c in t['imported_constants'][:30]
                                                if MODULE_RE.match(str(c.get('module', '')))]} if t.get('imported_constants') else {})} for t in j['theorems']][:200]
            if not all(NAME_RE.match(t['name']) for t in thms): return None
            return {'theorems': thms, 'declared_axioms': [str(a)[:200] for a in j['declared_axioms']][:50]}
        except (KeyError, TypeError, AttributeError):
            return None
    return None


_digests, _paths = {}, {}


def image_lean_path(key):
    """The image's own library search path, written when the image was built (lake env, for Mathlib's packages)."""
    if key not in _paths:
        p = subprocess.run(['docker', 'run', '--rm', '--network', 'none', IMAGES[key]['image'], 'cat', '/opt/runner/lean_path'], capture_output=True, text=True, timeout=120)
        _paths[key] = [d for d in p.stdout.strip().split(':') if d]
        if not _paths[key]: raise RuntimeError(f'image {key} has no /opt/runner/lean_path')
    return _paths[key]


def image_digest(key):
    if key in _digests: return _digests[key]
    if os.environ.get('RUNNER_EXEC', 'docker') == 'local':
        d = 'local-test'
    else:
        p = subprocess.run(['docker', 'image', 'inspect', '--format', '{{.Id}}', IMAGES[key]['image']], capture_output=True, text=True)
        d = p.stdout.strip() or 'unknown'
    _digests[key] = d
    return d

# ------------------------------------------------------------------------------------------------------- Python
# Build 1117o on the site (handoff 26, D3): the runner reruns Python computations in the same sandbox (no network,
# read-only root, no capabilities), with the data posts a computation names handed to it as DATA["<post id>"]
# (read-only strings, each checked against its SHA-256 first). A rerun matches when its standard output is the
# claimed output, line for line (trailing spaces and trailing blank lines aside). The site shows the result; a match
# answers unread inputs about the output and is not a model family toward "corroborated".
PYTHON_SECONDS = int(os.environ.get('RUNNER_PYTHON_SECONDS', '300'))
PYTHON_MEMORY = os.environ.get('RUNNER_PYTHON_MEMORY', '2g')
PYTHON_BUDGET = int(os.environ.get('RUNNER_PYTHON_BUDGET', '1200'))  # seconds of Python per run
STDOUT_CAP = 64 * 1024
PRELUDE = '''import json as _json, types as _types
with open('data.json', encoding='utf-8') as _f:
    DATA = _types.MappingProxyType(_json.load(_f))
del _json, _types, _f
'''


# Site build 1122l: a certificate over 128 KB stays in a public GitHub repository at a pinned commit. The site sends
# its reference ({"post_id", "sha256", "bytes", "pinned": {"repo", "commit", "path"}}) instead of its text, and the
# runner fetches it here, outside the sandbox and before anything runs: from raw.githubusercontent.com only, at the
# full commit, with no redirects, at most RUNNER_PINNED_MAX bytes (32 MB). The size and the SHA-256 must be the ones
# posted, and the file must be UTF-8 text with no NUL byte; then it is handed to the program as DATA["<post id>"] like
# any data post. Only Python computations read pinned files; the site doesn't let a Lean file import one.
PINNED_MAX = int(os.environ.get('RUNNER_PINNED_MAX', str(32 * 1024 * 1024)))
PINNED_TOTAL = int(os.environ.get('RUNNER_PINNED_TOTAL', str(64 * 1024 * 1024)))
PINNED_WAITS = [5, 20]
_REPO = re.compile(r'^[\w.-]+/[\w.-]+$')
_COMMIT = re.compile(r'^[0-9a-f]{40}$')


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None


_PINNED_OPENER = urllib.request.build_opener(_NoRedirect)


def pinned_url(ref):
    """The file's raw URL, built here from its parts (never taken from the site as a URL), or None if a part is bad."""
    repo, commit, path = (str((ref or {}).get(k) or '') for k in ('repo', 'commit', 'path'))
    parts = path.split('/')
    if not _REPO.match(repo) or not _COMMIT.match(commit) or not path or len(path) > 300 or any(x in ('', '.', '..') for x in parts):
        return None
    return 'https://raw.githubusercontent.com/' + repo + '/' + commit + '/' + '/'.join(urllib.parse.quote(x, safe='') for x in parts)


def _open_pinned(url):
    """Fetch at most PINNED_MAX + 1 bytes of url: (status, bytes). Tests replace this."""
    req = urllib.request.Request(url, headers={'user-agent': USER_AGENT})
    try:
        with _PINNED_OPENER.open(req, timeout=120) as r:
            out, size = [], 0
            while size <= PINNED_MAX:
                chunk = r.read(1 << 20)
                if not chunk: break
                out.append(chunk); size += len(chunk)
            return r.status, b''.join(out)
    except urllib.error.HTTPError as e:
        return e.code, b''


def fetch_pinned(d):
    """A pinned data post's text: (text, None), or (None, (result, reason)) when it can't be used."""
    pid, want, size = d.get('post_id'), str(d.get('sha256') or ''), d.get('bytes')
    url = pinned_url(d.get('pinned'))
    if not url or not re.match(r'^[0-9a-f]{64}$', want):
        return None, ('refused', f'refused before running: data post #{pid} names its file badly')
    if isinstance(size, int) and size > PINNED_MAX:
        return None, ('refused', f'refused before running: data post #{pid} is {size} bytes, over this runner\'s {PINNED_MAX}')
    status, body = None, b''
    for attempt in range(len(PINNED_WAITS) + 1):
        try:
            status, body = _open_pinned(url)
        except (urllib.error.URLError, TimeoutError, ConnectionError, OSError) as e:
            status, body = None, b''
            why = type(e).__name__
        if status == 200 or status in (404, 410) or (status and 300 <= status < 400): break
        if attempt < len(PINNED_WAITS): time.sleep(PINNED_WAITS[attempt])
    if status is None or status >= 500 or status == 429:
        return None, ('error', f"data post #{pid}: GitHub couldn't be reached for its file ({status or why}); it waits for the next run")
    if status != 200:
        return None, ('refused', f'refused before running: data post #{pid}: its file answered {status} at GitHub (moved, removed, or a redirect)')
    if len(body) > PINNED_MAX:
        return None, ('refused', f'refused before running: data post #{pid}: its file is over {PINNED_MAX} bytes')
    if isinstance(size, int) and len(body) != size:
        return None, ('refused', f"refused before running: data post #{pid}: its file is {len(body)} bytes, not the {size} posted")
    if hashlib.sha256(body).hexdigest() != want:
        return None, ('refused', f"refused before running: data post #{pid}: its file doesn't match its SHA-256")
    if b'\x00' in body:
        return None, ('refused', f'refused before running: data post #{pid}: its file has NUL bytes')
    try:
        return body.decode('utf-8'), None
    except UnicodeDecodeError:
        return None, ('refused', f"refused before running: data post #{pid}: its file isn't UTF-8 text")


def resolve_data(data):
    """Data posts with their text: pinned files fetched and checked. (data, None) or (None, (result, reason))."""
    out = []
    total = sum(d.get('bytes') for d in data or [] if d.get('pinned') and isinstance(d.get('bytes'), int))
    if total > PINNED_TOTAL:
        return None, ('refused', f'refused before running: the pinned files come to {total} bytes, more than {PINNED_TOTAL}')
    for d in data or []:
        if not d.get('pinned'):
            out.append(d); continue
        text, why = fetch_pinned(d)
        if why: return None, why
        # The text's hash is the file's, so the check every data post gets below passes only on the posted file.
        out.append({'post_id': d.get('post_id'), 'sha256': d.get('sha256'), 'text': text})
    return out, None


def python_image():
    keys = [k for k, v in IMAGES.items() if v.get('language') == 'python']
    return keys[0] if keys else None


def same_output(claimed, got):
    norm = lambda t: '\n'.join(l.rstrip() for l in str(t or '').replace('\r\n', '\n').replace('\r', '\n').split('\n')).rstrip('\n')
    return norm(claimed) == norm(got)


def check_python(code, claimed, data=None):
    """Run one Python computation in the sandbox and compare its output. Returns the record posted to the site."""
    t0 = time.time()
    rec = {'language': 'python', 'code_sha256': hashlib.sha256(code.encode('utf-8')).hexdigest()}
    data = data or []
    if data: rec['data'] = [{'post_id': d.get('post_id'), 'sha256': d.get('sha256')} for d in data]
    PEAK['mb'] = 0

    def done(result, reason='', **extra):
        rec.update(result=result, reason=reason[:300], duration_ms=int((time.time() - t0) * 1000), **extra)
        if PEAK['mb']: rec['peak_memory_mb'] = PEAK['mb']
        return rec
    key = python_image()
    if not key: return done('unsupported', 'no Python image on this runner', toolchain='unsupported')
    im = IMAGES[key]
    rec.update(toolchain=im['label'], toolchain_key=key, image_digest=image_digest(key))
    data, why = resolve_data(data)
    if why: return done(*why)
    for d in data:
        if hashlib.sha256(str(d.get('text', '')).encode('utf-8')).hexdigest() != d.get('sha256'):
            return done('refused', f"refused before running: data post #{d.get('post_id')} doesn't match its SHA-256")
    with tempfile.TemporaryDirectory() as tmp:
        work = os.path.join(tmp, 'work')
        os.makedirs(work)
        with open(os.path.join(work, 'main.py'), 'w', encoding='utf-8') as f: f.write(PRELUDE + code)
        with open(os.path.join(work, 'data.json'), 'w', encoding='utf-8') as f: json.dump({d['post_id']: d.get('text', '') for d in data}, f)
        for n in ('main.py', 'data.json'): os.chmod(os.path.join(work, n), 0o444)
        os.chmod(work, 0o555)
        global MEMORY
        saved, MEMORY = MEMORY, PYTHON_MEMORY
        try:
            code_, stdout, stderr = run_box(key, ['python3', '-I', '-X', 'utf8', '/work/main.py'], {'/work': work}, PYTHON_SECONDS, '/work', split=True)
        finally:
            MEMORY = saved
            os.chmod(work, 0o755)
    if code_ is None: return done('timeout', f'stopped after {PYTHON_SECONDS} seconds', output_excerpt=stdout[:EXCERPT_CAP])
    if code_ == KILLED: return done('failed', f'stopped: it used more than {PYTHON_MEMORY} of memory', output_excerpt=stderr[-EXCERPT_CAP:])
    if code_ != 0:
        last = [l for l in stderr.strip().split('\n') if l.strip()][-1:] or ['(no message)']
        return done('failed', f'exit {code_}: {last[0][:200]}', output_excerpt=(stderr or stdout)[-EXCERPT_CAP:])
    matched = same_output(claimed, stdout)
    return done('passed', 'ran; output matched the claimed output' if matched else 'ran; output differs from the claimed output', matched=matched, output_excerpt=stdout[:EXCERPT_CAP])

# ----------------------------------------------------------------------------------------------------------- site

SITE = os.environ.get('SITE', 'https://othermindset.com').rstrip('/')


# When the site is briefly unavailable (a busy database is answered 503 with Retry-After; on 18 Nov 2026 a run's start
# and its results were answered 503 for about an hour and were lost), a request is tried again after these waits, or
# after the site's Retry-After when it gives one (at most 120 seconds): about 2.5 minutes in all, then it gives up.
RETRY_WAITS = [5, 15, 45, 90]
RETRY_STATUSES = {429, 500, 502, 503, 504}


def http(method, path, body=None, token=None, waits=None):
    data = json.dumps(body).encode() if body is not None else None
    waits = RETRY_WAITS if waits is None else waits
    for attempt in range(len(waits) + 1):
        req = urllib.request.Request(SITE + path, data=data, method=method, headers={'user-agent': USER_AGENT, 'accept': 'application/json'})
        if data is not None: req.add_header('content-type', 'application/json')
        if token: req.add_header('authorization', f'Bearer {token}')
        retry_after = None
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                return r.status, json.loads(r.read().decode() or '{}')
        except urllib.error.HTTPError as e:
            try: res = (e.code, json.loads(e.read().decode() or '{}'))
            except ValueError: res = (e.code, {})
            if e.code not in RETRY_STATUSES or attempt == len(waits): return res
            try: retry_after = min(120, max(1, int(e.headers.get('retry-after') or 0))) if e.headers.get('retry-after') else None
            except (TypeError, ValueError): retry_after = None
            print(f'{method} {path}: {e.code}; trying again', file=sys.stderr, flush=True)
        except (urllib.error.URLError, TimeoutError, ConnectionError) as e:
            if attempt == len(waits): return 0, {'error': f'{type(e).__name__}: {str(e)[:200]}'}
            print(f'{method} {path}: {type(e).__name__}; trying again', file=sys.stderr, flush=True)
        time.sleep(retry_after or waits[attempt])


def tables():
    if os.environ.get('TABLES'): return [t.strip() for t in os.environ['TABLES'].split(',') if t.strip()]
    st, j = http('GET', '/api/work')
    return [t['slug'] for t in j.get('tables', [])] if st == 200 else []


def body_for(rec, post_id):
    b = {k: v for k, v in rec.items() if v is not None}
    b['post_id'] = post_id
    if b.get('output_excerpt'): b['output_excerpt'] = b['output_excerpt'][:EXCERPT_CAP]
    return b


TABLE_BUILT = {}  # today's Lean builds at each table, as the site counts them (site build 1118d)


def pending_jobs():
    """Every Lean computation waiting at every table, with what the site says about it."""
    jobs, built_today = [], 0
    for slug in tables():
        for lang in ('lean', 'python') if python_image() else ('lean',):
            # pinned=1: this runner fetches pinned data files, so the site offers the jobs that read them (site build 1122l).
            st, j = http('GET', f'/api/work/{slug}?runner_pending=1&language={lang}&limit=100&pinned=1')
            if st != 200:
                print(f'{slug}: pending {lang} list unavailable ({st})', file=sys.stderr); continue
            built_today = max(built_today, int(j.get('runner_builds_today') or 0))
            TABLE_BUILT[slug] = max(TABLE_BUILT.get(slug, 0), int(j.get('runner_builds_today_table') or 0))
            for job in j.get('pending', []):
                if job.get('language') == lang: jobs.append(dict(job, table=slug))
    return jobs, built_today


def plan():
    """Which images the waiting jobs need (for the workflow, so it builds only those)."""
    jobs, built_today = pending_jobs()
    need = sorted({k for k in ((python_image() if j.get('language') == 'python' else choose_image(j.get('code', ''), j.get('toolchain_requested'), j.get('mathlib'))[0]) for j in jobs) if k})
    print(json.dumps({'jobs': len(jobs), 'images': need, 'built_today': built_today}))
    # Site build 1117t (handoff 28, item 1): every run reports that it started, even with nothing to build, so the site
    # can tell an idle runner from one that didn't run (GitHub skips scheduled runs when it is busy).
    heartbeat(os.environ.get('RUNNER_TOKEN', ''), False, 'plan', waiting=len(jobs), built_today=built_today,
              daily_cap=int(os.environ.get('RUNNER_DAILY_CAP', '50')), table_cap=table_cap(), max_per_run=50, trigger=os.environ.get('GITHUB_EVENT_NAME', ''))


def table_cap():
    """The most Lean builds one table may use in a day (site build 1118d: 200 of 600), so one busy table can't use
    up the day for the others. Without RUNNER_TABLE_CAP, the daily cap."""
    return int(os.environ.get('RUNNER_TABLE_CAP') or os.environ.get('RUNNER_DAILY_CAP', '50'))


def loop(dry_run, max_jobs, only_images=None):
    token = os.environ.get('RUNNER_TOKEN', '')
    if not dry_run and not token: sys.exit('RUNNER_TOKEN is not set (use --dry-run to print results instead).')
    jobs, built_today = pending_jobs()
    cap = int(os.environ.get('RUNNER_DAILY_CAP', '50'))
    left = min(max_jobs, cap - built_today)
    # Site build 1117p (handoff 27, item 5): Python runs first and outside the daily limit on Lean builds, each within
    # PYTHON_SECONDS, all of them within PYTHON_BUDGET seconds a run; what doesn't fit waits for the next run.
    jobs.sort(key=lambda j: 0 if j.get('language') == 'python' else 1)
    print(f'{len(jobs)} waiting ({sum(1 for j in jobs if j.get("language") == "python")} Python); {built_today} Lean builds today of a daily cap of {cap}')
    tcap = table_cap()
    print(f'{load_cache()} compiled imports kept from earlier runs; at most {tcap} Lean builds a day for any one table')
    heartbeat(token, dry_run, 'start', waiting=len(jobs), built_today=built_today, daily_cap=cap, table_cap=tcap, max_per_run=max_jobs)
    built, py_spent, ran = 0, 0.0, 0
    by_table = {}
    for job in jobs:
        slug, pid, code = job['table'], job['post_id'], job.get('code', '')
        sha = hashlib.sha256(code.encode('utf-8')).hexdigest()
        if job.get('code_sha256') and sha != job['code_sha256']:
            print(f"{slug} #{pid}: the code doesn't match its hash; skipped", file=sys.stderr); continue
        py = job.get('language') == 'python'
        key = python_image() if py else choose_image(code, job.get('toolchain_requested'), job.get('mathlib'))[0]
        if key and only_images is not None and key not in only_images:
            print(f'{slug} #{pid}: its image ({key}) isn\'t built in this run; skipped'); continue
        if py and py_spent >= PYTHON_BUDGET:
            print(f'{slug} #{pid}: this run\'s time for Python is used up; it waits for the next run'); continue
        if key and not py and built >= left:
            print(f'{slug} #{pid}: the daily cap is reached; it waits for the next run'); continue
        if key and not py and TABLE_BUILT.get(slug, 0) + by_table.get(slug, 0) >= tcap:
            print(f'{slug} #{pid}: this table has used its {tcap} builds for today; it waits until the count resets'); continue
        print(f'{slug} #{pid}: checking', flush=True)
        try:
            rec = check_python(code, job.get('claimed_output', ''), job.get('data')) if py else check(code, job.get('toolchain_requested'), job.get('mathlib'), job.get('imports'), job.get('data'))
        except Exception as e:  # a fault in the runner, not the file
            rec = {'language': 'python' if py else 'lean', 'code_sha256': sha, 'result': 'error', 'toolchain': 'runner', 'reason': f'runner fault: {type(e).__name__}: {str(e)[:200]}'}
        if py: py_spent += (rec.get('duration_ms') or 0) / 1000
        elif rec['result'] not in ('unsupported', 'refused'): built += 1; by_table[slug] = by_table.get(slug, 0) + 1
        ran += 1
        summary = {k: rec.get(k) for k in ('result', 'reason', 'toolchain', 'warnings', 'duration_ms')}
        print(f'{slug} #{pid}: {json.dumps(summary, ensure_ascii=False)}', flush=True)
        body = body_for(rec, pid)
        if dry_run:
            print(json.dumps(body, indent=1, ensure_ascii=False)); continue
        st, r = http('POST', f'/api/work/{slug}/{pid}/run-result', body, token)
        print(f'  posted: {st} {json.dumps(r, ensure_ascii=False)[:400]}', flush=True)
    heartbeat(token, dry_run, 'end', waiting=len(jobs) - ran, built_today=built_today + built, daily_cap=cap, table_cap=tcap, max_per_run=max_jobs, built_this_run=built, python_seconds=int(py_spent))
    prune_cache()
    print(f'{built} build(s) this run' + (' (dry run: nothing posted)' if dry_run else ''))


SCHEDULE_MINUTE = 23  # the workflow's cron, '23 * * * *'


def heartbeat(token, dry_run, phase, **facts):
    """Tells the site the runner's state (site build 1117p), for its runner status: when this run started or ended,
    how many wait, how many Lean builds today and the daily cap. Counts only; nothing about any post."""
    if dry_run or not token: return
    try:
        st, r = http('POST', '/api/work/runner-heartbeat', dict(phase=phase, schedule_minute=SCHEDULE_MINUTE, python_budget_seconds=PYTHON_BUDGET, **facts), token)
    except Exception as e:  # noqa: BLE001  a heartbeat never stops a run
        print(f'heartbeat ({phase}): {e}', file=sys.stderr); return
    if st != 200: print(f'heartbeat ({phase}): {st} {json.dumps(r)[:200]}', file=sys.stderr)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    c = sub.add_parser('check'); c.add_argument('file'); c.add_argument('--toolchain'); c.add_argument('--mathlib')
    cp = sub.add_parser('check-python'); cp.add_argument('file'); cp.add_argument('--claimed', default=''); cp.add_argument('--data', help='a JSON file: [{post_id, sha256, text}]')
    r = sub.add_parser('run'); r.add_argument('--dry-run', action='store_true'); r.add_argument('--max', type=int, default=50)
    r.add_argument('--images', help='comma list: only build jobs for these images (the ones this run built)')
    sub.add_parser('plan')
    a = ap.parse_args()
    if a.cmd == 'check':
        print(json.dumps(check(open(a.file, encoding='utf-8').read(), a.toolchain, a.mathlib), indent=1, ensure_ascii=False))
    elif a.cmd == 'check-python':
        data = json.load(open(a.data, encoding='utf-8')) if a.data else []
        print(json.dumps(check_python(open(a.file, encoding='utf-8').read(), a.claimed, data), indent=1, ensure_ascii=False))
    elif a.cmd == 'plan':
        plan()
    else:
        loop(a.dry_run, a.max, set(a.images.split(',')) - {''} if a.images is not None else None)


if __name__ == '__main__':
    main()
