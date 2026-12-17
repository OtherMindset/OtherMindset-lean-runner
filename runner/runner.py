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


def run_box(image, cmd, mounts, seconds, workdir, split=False, memory=None, cpus=None, ro_out=False):
    """Run cmd for an image. Returns (exit code or None on timeout, log), or with split (exit code, stdout, stderr).
    docker: the sandbox; local: testing only. memory and cpus default to the hourly lane's (RUNNER_MEMORY, 2 CPUs); the
    heavy lane passes its own (site build 1122m). ro_out mounts /out read-only too (a C/C++ run reads its program)."""
    memory = memory or MEMORY
    cpus = str(cpus or '2')
    out = lambda o, e: (o or b'').decode('utf-8', 'replace')[:STDOUT_CAP] if split else None
    im = IMAGES[image]
    if os.environ.get('RUNNER_EXEC', 'docker') == 'local':
        # Testing only: Lean runs directly, unsandboxed, with the container's paths mapped onto local ones.
        loc = json.load(open(os.environ['RUNNER_LOCAL']))[image]
        paths = dict(mounts, **{'/opt/runner': os.path.join(ROOT, 'lean')})
        def local(arg):
            for inside, outside in paths.items():
                if arg == inside or arg.startswith(inside + '/'): return outside + arg[len(inside):]
            if ' ' in arg:  # a shell command (C/C++ runs): its paths too
                for inside, outside in paths.items(): arg = arg.replace(' ' + inside + '/', ' ' + outside + '/')
            return arg
        rcmd = [local(c) for c in cmd]
        rcmd[0] = loc.get('tools', {}).get(rcmd[0]) or os.path.join(loc['bin'], rcmd[0])
        lean_path = loc['lean_path'] + [mounts[d] for d in ('/deps', '/checks') if d in mounts]
        env = {'PATH': f"{loc['bin']}:/usr/bin:/bin", 'LEAN_PATH': ':'.join(lean_path), 'HOME': tempfile.gettempdir(), **({'DATA_DIR': mounts['/data']} if '/data' in mounts else {})}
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
            '--pids-limit', '512', '--memory', memory, '--memory-swap', memory, '--cpus', cpus, '--ulimit', 'fsize=2000000000',
            '-e', 'HOME=/tmp', '-w', workdir]
    if im.get('language', 'lean') == 'lean':
        args[-2:-2] = ['-e', 'LEAN_PATH=' + ':'.join(image_lean_path(image) + [d for d in ('/deps', '/checks') if d in mounts])]
    for inside, outside in mounts.items():
        ro = ':ro' if inside != '/out' or ro_out else ''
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


# Imports already through the kernel replay in this run, by image, module and the SHA-256 of the compiled module
# (27 Nov 2026). A chain's file 30 used to replay files 1 to 29 again, each in its own process that loads Mathlib,
# though each had passed minutes before in the same run: on the Yang-Mills chain a job grew from 3 to 6 minutes as
# the chain went on. The same compiled bytes get the same answer, so an import is replayed once per run; Main is
# replayed every time, as before. Kept for the run only.
REPLAYED = set()


def olean_digest(path):
    """SHA-256 of a compiled module, or None if it can't be read."""
    try:
        with open(path, 'rb') as f: return hashlib.sha256(f.read()).hexdigest()
    except OSError:
        return None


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
        # The import's toolchain and pre-screen are checked before the cache is (27 Nov 2026): a module built for
        # another job in the run used to be taken as it was, so the same import passed or was "unsupported" depending
        # on whether an earlier job had built it. Both checks read only the text.
        if not imp.get('generated'):
            # The import's own post names its toolchain and Mathlib when its file's header doesn't (site build 1117h).
            ikey, why = choose_image(code, imp.get('toolchain_requested'), imp.get('mathlib'))
            if ikey != key: return done('unsupported', f"the import #{imp.get('post_id')} needs {ikey or why}, not this file's toolchain")
            screened = prescreen(code)
            if screened: return done('refused', f"the import #{imp.get('post_id')} is {screened}")
        cached = OLEAN_CACHE.get((key, mod, imp.get('code_sha256')))
        if cached and os.path.isfile(cached):
            shutil.copyfile(cached, os.path.join(jdeps, 'LongTable', f'{short}.olean'))
            os.utime(cached)  # used now: pruning drops the modules used longest ago
            continue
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

    # Site build 1122l: pinned files are not for Lean (the site refuses them for Lean too).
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
        # 2. Kernel replay, in a separate process: each module's own declarations (Main's, then each import's) through
        #    the kernel again, against an environment loaded from .olean files. leanchecker runs without --fresh, so
        #    Mathlib and Lean core are trusted, not replayed (the operator's reply 9, item 2).
        for mod in ['Main'] + [i['module'] for i in imports]:
            seen = None
            if mod != 'Main':
                digest = olean_digest(os.path.join(jchk, 'LongTable', f"{mod.split('.', 1)[1]}.olean"))
                seen = (key, mod, digest) if digest else None
                if seen in REPLAYED:
                    continue
            cmd = im['replay'][:-1] + [mod] if im['replay'][-1] == 'Main' else im['replay']
            rc, rlog = run_box(key, cmd, {'/checks': jchk}, CHECK_SECONDS, '/checks')
            if rc is None:
                return done('timeout', 'the kernel replay ran past the time limit', output_excerpt=rlog[-EXCERPT_CAP:])
            if rc == KILLED:
                return done('error', f'the kernel replay ran out of memory (the limit is {MEMORY})', output_excerpt=rlog[-EXCERPT_CAP:])
            if rc != 0:
                m = re.search(r"declaration '([^'\n]{1,200})'", rlog) or re.search(r"'([^'\n]{1,200})' has type", rlog)
                return done('failed', f"the kernel replay rejected {m.group(1) if m else 'a declaration'}{'' if mod == 'Main' else f' in the import {mod}'}", output_excerpt=rlog[-EXCERPT_CAP:])
            if seen:
                REPLAYED.add(seen)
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
        trim_closures(thms)
        rec['theorems'] = thms
        if report.get('declarations') is not None: rec['declarations'] = report['declarations']   # site build 1217a (B1)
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


NONVACUITY = ('no_hypotheses', 'witnessed', 'unwitnessed', 'error')
UNIVERSE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']{0,60} := [0-9A-Za-z_.' +()]{1,80}$")


def nonvacuity_of(x):
    """The report's non-vacuity on one theorem (the owner's handoff 45, Part 3 item 3), strictly checked: reported,
    never a reason to fail a build."""
    if not isinstance(x, dict) or x.get('result') not in NONVACUITY: return None
    out = {'result': x['result']}
    if isinstance(x.get('hypotheses'), int) and 0 <= x['hypotheses'] < 1000: out['hypotheses'] = x['hypotheses']
    if x['result'] == 'witnessed':
        if not (isinstance(x.get('witness'), str) and NAME_RE.match(x['witness'])): return None
        out['witness'] = x['witness']
        # The universe levels the witness fixed (the operator's reply 9, item 5), e.g. ["u_1 := 0"]; dropped unless
        # well formed.
        u = x.get('universes')
        if isinstance(u, list) and 0 < len(u) <= 16 and all(isinstance(s, str) and UNIVERSE_RE.match(s) for s in u):
            out['universes'] = u
    return out


DECL_KINDS = ('theorem', 'definition', 'instance', 'structure', 'class', 'inductive', 'opaque', 'axiom')
LIB_MODULE_RE = re.compile(r'^[A-Z][A-Za-z0-9_.\']{0,120}$')


def named_list(items, cap, table=False):
    """[{name, module}] from the report, strictly checked: a table module is Main (this file) or a post's module."""
    out = []
    for c in items[:cap]:
        if not isinstance(c, dict): continue
        n, m = str(c.get('name', ''))[:300], str(c.get('module', ''))[:120]
        if not NAME_RE.match(n): continue
        if table and not (m == 'Main' or MODULE_RE.match(m)): continue
        if not table and not LIB_MODULE_RE.match(m): continue
        out.append({'name': n, 'module': m})
    return out


CLOSURE_TOTAL = 6000   # entries of statement_closure and library_constants in one record (the site keeps as many)


def trim_closures(thms):
    """Keeps the whole record's closures within CLOSURE_TOTAL entries, in theorem order; the site says when it cut."""
    left = CLOSURE_TOTAL
    for t in thms:
        for k in ('statement_closure', 'library_constants'):
            if k in t:
                t[k] = t[k][:max(0, left)]
                left -= len(t[k])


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
                     **({'nonvacuity': nv} if (nv := nonvacuity_of(t.get('nonvacuity'))) else {}),
                     # Site build 1201dd (audit item 4, known values): closed theorems whose proofs apply this one.
                     **({'instances': [str(x) for x in t['instances'] if isinstance(x, str) and NAME_RE.match(x)][:5]} if isinstance(t.get('instances'), list) else {}),
                     **({'closed': t['closed']} if isinstance(t.get('closed'), bool) else {}),
                     **({'imported_constants': [{'name': str(c['name'])[:200], 'module': str(c['module'])[:80]} for c in t['imported_constants'][:30]
                                                if MODULE_RE.match(str(c.get('module', '')))]} if t.get('imported_constants') else {}),
                     # Site build 1217a (the handoff of 17 Dec, A2 and C1): what the statement rests on, transitively
                     # through this file's and its imports' declarations, and the library constants it names.
                     **({'statement_closure': named_list(t['statement_closure'], 300, table=True)} if isinstance(t.get('statement_closure'), list) else {}),
                     **({'library_constants': named_list(t['library_constants'], 150)} if isinstance(t.get('library_constants'), list) else {})} for t in j['theorems']][:200]
            if not all(NAME_RE.match(t['name']) for t in thms): return None
            decls = [{'name': str(d['name'])[:300], 'kind': d['kind']} for d in (j.get('declarations') or [])[:500]
                     if isinstance(d, dict) and d.get('kind') in DECL_KINDS and NAME_RE.match(str(d.get('name', '')))]
            return {'theorems': thms, 'declared_axioms': [str(a)[:200] for a in j['declared_axioms']][:50],
                    **({'declarations': decls} if j.get('declarations') is not None else {})}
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
# The program's data: DATA["<id>"] for each data post that carries its text (read-only strings, as before), and, for
# a file pinned at GitHub (site build 1122m), DATA_FILE["<id>"]: the file mapped read-only from /data, with .view (a
# read-only memoryview of its bytes), .lines() (its lines, decoded as UTF-8), .size and len(). The program never opens
# a file itself; this prelude does, and the files' directory is mounted read-only.
PRELUDE = '''import json as _json, types as _types, os as _os, mmap as _mmap
with open('data.json', encoding='utf-8') as _f:
    DATA = _types.MappingProxyType(_json.load(_f))
class _PinnedFile:
    __slots__ = ('view', 'size', '_m')
    def __init__(self, path):
        with open(path, 'rb') as f:
            self.size = _os.fstat(f.fileno()).st_size
            self._m = _mmap.mmap(f.fileno(), 0, access=_mmap.ACCESS_READ) if self.size else b''
        self.view = memoryview(self._m).toreadonly()
    def __len__(self):
        return self.size
    def lines(self, encoding='utf-8'):
        start, m = 0, self._m
        while start < self.size:
            end = m.find(b'\\n', start)
            if end < 0: end = self.size
            yield bytes(m[start:end]).decode(encoding)
            start = end + 1
with open('pinned.json', encoding='utf-8') as _f:
    DATA_FILE = _types.MappingProxyType({_k: _PinnedFile(_os.path.join(_os.environ.get('DATA_DIR', '/data'), _k)) for _k in _json.load(_f)})
del _json, _types, _f, _mmap, _PinnedFile
'''


# Site builds 1122l and 1122m: a certificate over 128 KB stays in a public GitHub repository at a pinned commit. The
# site sends its reference ({"post_id", "sha256", "bytes", "pinned": {"repo", "commit", "path"}}) instead of its text;
# the server never fetches it. The runner fetches it here, outside the sandbox and before anything runs: from
# raw.githubusercontent.com only, with the URL built from the parts (never taken from the site as a URL), at the full
# commit, with no redirects, and at most RUNNER_PINNED_MAX bytes (100 MB, GitHub's limit for a file). The size and
# SHA-256 must be the ones posted, or the run is refused naming both hashes. A file is fetched once a run (kept by its
# hash), written to a directory mounted read-only, and read by Python as DATA_FILE["<id>"], by C and C++ on standard
# input or a numbered descriptor. Lean files never read pinned files (the site refuses the import; so does check()).
PINNED_MAX = int(os.environ.get('RUNNER_PINNED_MAX', str(100 * 1024 * 1024)))
PINNED_WAITS = [5, 20]
PINNED_CACHE = {}  # sha256 -> path of the checked file, for this run
_PINNED_DIR = []  # the run's directory for fetched files (made when first needed)


def pinned_dir():
    if not _PINNED_DIR: _PINNED_DIR.append(tempfile.mkdtemp(prefix='lrpinned-'))
    return _PINNED_DIR[0]
_REPO = re.compile(r'^[\w.-]+/[\w.-]+$')
_COMMIT = re.compile(r'^[0-9a-f]{40}$')


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None


_PINNED_OPENER = urllib.request.build_opener(_NoRedirect)


def pinned_url(ref):
    '''The file's raw URL, built here from its parts, or None if a part is bad.'''
    repo, commit, path = (str((ref or {}).get(k) or '') for k in ('repo', 'commit', 'path'))
    parts = path.split('/')
    if not _REPO.match(repo) or not _COMMIT.match(commit) or not path or len(path) > 300 or any(x in ('', '.', '..') for x in parts):
        return None
    return 'https://raw.githubusercontent.com/' + repo + '/' + commit + '/' + '/'.join(urllib.parse.quote(x, safe='') for x in parts)


def _open_pinned(url, dest):
    '''Stream url into dest, at most PINNED_MAX + 1 bytes: (status, size, sha256). Tests replace this.'''
    req = urllib.request.Request(url, headers={'user-agent': USER_AGENT})
    h, size = hashlib.sha256(), 0
    try:
        with _PINNED_OPENER.open(req, timeout=120) as r, open(dest, 'wb') as f:
            while size <= PINNED_MAX:
                chunk = r.read(1 << 20)
                if not chunk: break
                f.write(chunk); h.update(chunk); size += len(chunk)
            return r.status, size, h.hexdigest()
    except urllib.error.HTTPError as e:
        return e.code, 0, ''


def fetch_pinned(d, into=None):
    '''A pinned data post's file, checked: (path, None), or (None, (result, reason)) when it can't be used.'''
    pid, want, size = d.get('post_id'), str(d.get('sha256') or ''), d.get('bytes')
    url = pinned_url(d.get('pinned'))
    if not url or not re.match(r'^[0-9a-f]{64}$', want) or not isinstance(size, int) or size <= 0:
        return None, ('refused', f'refused before running: data post #{pid} names its file badly')
    if size > PINNED_MAX:
        return None, ('refused', f"refused before running: data post #{pid} is {size} bytes, over this runner's {PINNED_MAX}")
    if want in PINNED_CACHE and os.path.exists(PINNED_CACHE[want]):
        return PINNED_CACHE[want], None
    dest = os.path.join(into or pinned_dir(), f'fetch-{want}')
    status, got, have, why = None, 0, '', ''
    for attempt in range(len(PINNED_WAITS) + 1):
        try:
            status, got, have = _open_pinned(url, dest)
        except (urllib.error.URLError, TimeoutError, ConnectionError, OSError) as e:
            status, why = None, type(e).__name__
        if status == 200 or status in (404, 410) or (status and 300 <= status < 400): break
        if attempt < len(PINNED_WAITS): time.sleep(PINNED_WAITS[attempt])
    if status is None or status >= 500 or status == 429:
        return None, ('error', f"data post #{pid}: GitHub couldn't be reached for its file ({status or why}); it waits for the next run")
    if status != 200:
        return None, ('refused', f'refused before running: data post #{pid}: its file answered {status} at GitHub (moved, removed, or a redirect)')
    if got > PINNED_MAX:
        return None, ('refused', f'refused before running: data post #{pid}: its file is over {PINNED_MAX} bytes')
    if got != size:
        return None, ('refused', f'refused before running: data post #{pid}: its file is {got} bytes, not the {size} posted')
    if have != want:
        return None, ('refused', f'refused before running: data post #{pid}: its file has SHA-256 {have}, not the {want} posted')
    os.chmod(dest, 0o444)
    PINNED_CACHE[want] = dest
    return dest, None


def stage_data(data, work, datadir):
    '''Data posts for a run: text ones checked against their SHA-256 and written to data.json (Python's DATA) and to
    datadir; pinned ones fetched, checked, and linked into datadir. Returns (ids in order, pinned ids) or a refusal.'''
    order, pinned = [], []
    texts = {}
    for d in data or []:
        pid = str(d.get('post_id') or '')
        if not re.match(r'^[a-z0-9-]{6,40}$', pid):
            return None, ('refused', 'refused before running: a data post id is malformed')
        if d.get('pinned'):
            path, why = fetch_pinned(d)
            if why: return None, why
            os.link(path, os.path.join(datadir, pid)) if os.stat(path).st_dev == os.stat(datadir).st_dev else shutil.copyfile(path, os.path.join(datadir, pid))
            pinned.append(pid)
        else:
            text = str(d.get('text', ''))
            if hashlib.sha256(text.encode('utf-8')).hexdigest() != d.get('sha256'):
                return None, ('refused', f"refused before running: data post #{pid} doesn't match its SHA-256")
            texts[pid] = text
            with open(os.path.join(datadir, pid), 'w', encoding='utf-8') as f: f.write(text)
        os.chmod(os.path.join(datadir, pid), 0o444)
        order.append(pid)
    with open(os.path.join(work, 'data.json'), 'w', encoding='utf-8') as f: json.dump(texts, f)
    with open(os.path.join(work, 'pinned.json'), 'w', encoding='utf-8') as f: json.dump(pinned, f)
    return (order, pinned), None


def python_image():
    keys = [k for k, v in IMAGES.items() if v.get('language') == 'python']
    return keys[0] if keys else None


def c_image():
    keys = [k for k, v in IMAGES.items() if v.get('language') == 'c']
    return keys[0] if keys else None


def same_output(claimed, got):
    norm = lambda t: '\n'.join(l.rstrip() for l in str(t or '').replace('\r\n', '\n').replace('\r', '\n').split('\n')).rstrip('\n')
    return norm(claimed) == norm(got)


def limit_words(seconds):
    return f'{seconds // 60} minutes' if seconds >= 600 and seconds % 60 == 0 else f'{seconds} seconds'


def check_python(code, claimed, data=None, seconds=None, memory=None, cpus=None):
    '''Run one Python computation in the sandbox and compare its output. Returns the record posted to the site.
    seconds, memory and cpus are the heavy lane's limits (site build 1122m); the hourly lane uses its own.'''
    t0 = time.time()
    seconds, memory = seconds or PYTHON_SECONDS, memory or PYTHON_MEMORY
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
    with tempfile.TemporaryDirectory() as tmp:
        work, datadir = os.path.join(tmp, 'work'), os.path.join(tmp, 'data')
        os.makedirs(work); os.makedirs(datadir)
        staged, why = stage_data(data, work, datadir)
        if why: return done(*why)
        with open(os.path.join(work, 'main.py'), 'w', encoding='utf-8') as f: f.write(PRELUDE + code)
        for n in ('main.py', 'data.json', 'pinned.json'): os.chmod(os.path.join(work, n), 0o444)
        os.chmod(work, 0o555); os.chmod(datadir, 0o555)
        try:
            code_, stdout, stderr = run_box(key, ['python3', '-I', '-X', 'utf8', '/work/main.py'], {'/work': work, '/data': datadir}, seconds, '/work', split=True, memory=memory, cpus=cpus)
        finally:
            os.chmod(work, 0o755); os.chmod(datadir, 0o755)
    if code_ is None: return done('timeout', f'stopped after {limit_words(seconds)}', output_excerpt=stdout[:EXCERPT_CAP])
    if code_ == KILLED: return done('failed', f'stopped: it used more than {memory} of memory', output_excerpt=stderr[-EXCERPT_CAP:])
    if code_ != 0:
        last = [l for l in stderr.strip().split('\n') if l.strip()][-1:] or ['(no message)']
        return done('failed', f'exit {code_}: {last[0][:200]}', output_excerpt=(stderr or stdout)[-EXCERPT_CAP:])
    matched = same_output(claimed, stdout)
    return done('passed', 'ran; output matched the claimed output' if matched else 'ran; output differs from the claimed output', matched=matched, output_excerpt=stdout[:EXCERPT_CAP])

# ------------------------------------------------------------------------------------------------------- C and C++
# Site build 1122m (the heavy lane): C and C++ computations, compiled in the sandbox by a fixed command against GMP,
# MPFR and FLINT 3 (which includes Arb), in the image c-gcc-flint3. The build and the run are two containers of the
# hourly kind (no network, read-only root, non-root, no capabilities, a process limit), with the heavy limits; only the
# build gets a writable /out, and the run reads the program from it read-only. The program reads its first data post
# on standard input and the others on descriptors 3, 4, ... (from /data, read-only), and writes its output on standard
# output, compared line by line with the claimed output as for Python.
# A pre-screen first, a convenience like the Lean one (the sandbox is what decides): the headers must be standard ones
# apart from process, file-system and network headers, or gmp.h, gmpxx.h, mpfr.h or flint/*.h; outside comments and
# strings there may be no system, popen, fork, exec*, fopen, socket or inline assembly; and no run of 160 letters,
# digits, "+" or "/" (an encoded blob), as on the site.
C_HEADERS = {'assert.h', 'complex.h', 'ctype.h', 'errno.h', 'fenv.h', 'float.h', 'inttypes.h', 'iso646.h', 'limits.h', 'locale.h', 'math.h',
             'setjmp.h', 'stdalign.h', 'stdarg.h', 'stdatomic.h', 'stdbool.h', 'stddef.h', 'stdint.h', 'stdio.h', 'stdlib.h', 'stdnoreturn.h',
             'string.h', 'tgmath.h', 'threads.h', 'time.h', 'uchar.h', 'wchar.h', 'wctype.h'}
CPP_HEADERS = {'algorithm', 'any', 'array', 'atomic', 'barrier', 'bit', 'bitset', 'cassert', 'cctype', 'cerrno', 'cfenv', 'cfloat', 'charconv', 'chrono',
               'cinttypes', 'climits', 'clocale', 'cmath', 'compare', 'complex', 'concepts', 'condition_variable', 'cstdarg', 'cstddef', 'cstdint',
               'cstdio', 'cstdlib', 'cstring', 'ctime', 'cuchar', 'cwchar', 'cwctype', 'deque', 'exception', 'execution', 'expected', 'format',
               'forward_list', 'functional', 'future', 'initializer_list', 'iomanip', 'ios', 'iosfwd', 'iostream', 'istream', 'iterator', 'latch',
               'limits', 'list', 'locale', 'map', 'memory', 'memory_resource', 'mutex', 'new', 'numbers', 'numeric', 'optional', 'ostream', 'queue',
               'random', 'ranges', 'ratio', 'regex', 'scoped_allocator', 'semaphore', 'set', 'shared_mutex', 'source_location', 'span', 'sstream',
               'stack', 'stdexcept', 'stop_token', 'streambuf', 'string', 'string_view', 'syncstream', 'system_error', 'thread', 'tuple',
               'type_traits', 'typeindex', 'typeinfo', 'unordered_map', 'unordered_set', 'utility', 'valarray', 'variant', 'vector', 'version'}
LIB_HEADER_RE = re.compile(r'^(?:gmp\.h|gmpxx\.h|mpfr\.h|flint/[A-Za-z0-9_]+\.h)$')
C_FORBIDDEN_RE = re.compile(r'\b(system|popen|pclose|fork|vfork|execl|execlp|execle|execv|execvp|execvpe|execve|fexecve|posix_spawn|posix_spawnp|fopen|fopen64|freopen|'
                            r'socket|socketpair|connect|syscall|dlopen|asm|__asm|__asm__)\b')
C_HEAVY_SECONDS_COMPILE = 600


def c_strip(code):
    '''The code without comments, string literals and character literals (so a word in them isn't read as a call).'''
    out, i, n = [], 0, len(code)
    while i < n:
        c = code[i]
        if code.startswith('//', i):
            j = code.find('\n', i); i = n if j < 0 else j
        elif code.startswith('/*', i):
            j = code.find('*/', i + 2); i = n if j < 0 else j + 2; out.append(' ')
        elif c in '"\'':
            j = i + 1
            while j < n and code[j] != c:
                j += 2 if code[j] == '\\' else 1
            i = j + 1; out.append('""')
        else:
            out.append(c); i += 1
    return ''.join(out)


def prescreen_c(code, language):
    bare = c_strip(code)
    for m in re.finditer(r'^[ \t]*#[ \t]*include[ \t]*([<"])([^>"\n]*)[>"]', code, re.M):
        name = m.group(2).strip()
        if m.group(1) == '"' or not (name in C_HEADERS or (language == 'cpp' and name in CPP_HEADERS) or LIB_HEADER_RE.match(name)):
            return f"refused before building: it includes {name}, which isn't an allowed header"
    if re.search(r'^[ \t]*#[ \t]*include(?![ \t]*[<"])', code, re.M):
        return 'refused before building: an #include the pre-screen can\'t read'
    m = C_FORBIDDEN_RE.search(bare)
    if m: return f'refused before building: it calls {m.group(1)}'
    if re.search(r'[A-Za-z0-9+/]{160,}', code):
        return 'refused before building: a run of 160 or more letters, digits, "+" or "/" (an encoded string, or a number literal: build it from short pieces)'
    return None


def c_versions(key):
    '''The compiler and library versions the image recorded when it was built (/opt/runner/versions.json).'''
    if os.environ.get('RUNNER_EXEC', 'docker') == 'local':
        loc = json.load(open(os.environ['RUNNER_LOCAL']))[key]
        return loc.get('versions', {})
    p = subprocess.run(['docker', 'run', '--rm', '--network', 'none', IMAGES[key]['image'], 'cat', '/opt/runner/versions.json'], capture_output=True, text=True)
    try: return json.loads(p.stdout)
    except ValueError: return {}


def check_c(code, language, claimed, data=None, seconds=None, memory=None, cpus=None):
    '''Compile and run one C or C++ computation in the sandbox and compare its output (the heavy lane only).'''
    t0 = time.time()
    seconds, memory = seconds or PYTHON_SECONDS, memory or MEMORY
    rec = {'language': language, 'code_sha256': hashlib.sha256(code.encode('utf-8')).hexdigest()}
    data = data or []
    if data: rec['data'] = [{'post_id': d.get('post_id'), 'sha256': d.get('sha256')} for d in data]
    PEAK['mb'] = 0

    def done(result, reason='', **extra):
        rec.update(result=result, reason=reason[:300], duration_ms=int((time.time() - t0) * 1000), **extra)
        if PEAK['mb']: rec['peak_memory_mb'] = PEAK['mb']
        return rec
    key = c_image()
    if not key: return done('unsupported', 'no C/C++ image on this runner', toolchain='unsupported')
    im = IMAGES[key]
    v = c_versions(key)
    cc = 'g++' if language == 'cpp' else 'gcc'
    src = 'main.cpp' if language == 'cpp' else 'main.c'
    cmd = [cc, '-O2', '-std=c++17' if language == 'cpp' else '-std=gnu17', '-o', '/out/main', f'/work/{src}', '-lflint', '-lmpfr', '-lgmp', '-lm']
    rec.update(toolchain=f"{im['label']}", toolchain_key=key, image_digest=image_digest(key),
               build={'compiler': v.get(cc, cc), 'compile_command': ' '.join(cmd), 'libraries': {k: v[k] for k in ('gmp', 'mpfr', 'flint') if v.get(k)}})
    screened = prescreen_c(code, language)
    if screened: return done('refused', screened, output_excerpt=screened)
    with tempfile.TemporaryDirectory() as tmp:
        work, datadir, out = os.path.join(tmp, 'work'), os.path.join(tmp, 'data'), os.path.join(tmp, 'out')
        for d in (work, datadir, out): os.makedirs(d)
        staged, why = stage_data(data, work, datadir)
        if why: return done(*why)
        order = staged[0]
        with open(os.path.join(work, src), 'w', encoding='utf-8') as f: f.write(code)
        os.chmod(os.path.join(work, src), 0o444); os.chmod(work, 0o555); os.chmod(datadir, 0o555); os.chmod(out, 0o777)
        try:
            ccode, log = run_box(key, cmd, {'/work': work, '/out': out}, min(C_HEAVY_SECONDS_COMPILE, seconds), '/work', memory=memory, cpus=cpus)
            if ccode is None: return done('timeout', 'the build stopped after its time limit', output_excerpt=log[-EXCERPT_CAP:])
            if ccode == KILLED: return done('failed', f'the build used more than {memory} of memory', output_excerpt=log[-EXCERPT_CAP:])
            if ccode != 0 or not os.path.exists(os.path.join(out, 'main')):
                err = next((l for l in log.split('\n') if ' error' in l or 'error:' in l), log.strip().split('\n')[-1:][0] if log.strip() else 'the build failed')
                return done('failed', f'the build failed: {err[:200]}', output_excerpt=log[-EXCERPT_CAP:])
            left = max(1, int(seconds - (time.time() - t0)))
            redirect = ' '.join([f'< /data/{order[0]}' if order else '< /dev/null'] + [f'{3 + i}< /data/{pid}' for i, pid in enumerate(order[1:])])
            rcode, stdout, stderr = run_box(key, ['sh', '-c', f'exec /out/main {redirect}'], {'/data': datadir, '/out': out}, left, '/tmp', split=True, memory=memory, cpus=cpus, ro_out=True)
        finally:
            os.chmod(work, 0o755); os.chmod(datadir, 0o755)
    if rcode is None: return done('timeout', f'stopped after {limit_words(seconds)}', output_excerpt=stdout[:EXCERPT_CAP])
    if rcode == KILLED: return done('failed', f'stopped: it used more than {memory} of memory', output_excerpt=stderr[-EXCERPT_CAP:])
    if rcode != 0:
        last = [l for l in stderr.strip().split('\n') if l.strip()][-1:] or ['(no message)']
        return done('failed', f'exit {rcode}: {last[0][:200]}', output_excerpt=(stderr or stdout)[-EXCERPT_CAP:])
    matched = same_output(claimed, stdout)
    return done('passed', 'ran; output matched the claimed output' if matched else 'ran; output differs from the claimed output', matched=matched, output_excerpt=stdout[:EXCERPT_CAP])

# ----------------------------------------------------------------------------------------------------------- site

SITE = os.environ.get('SITE', 'https://othermindset.com').rstrip('/')


# When the site is briefly unavailable (a busy database is answered 503 with Retry-After; on 18 Nov 2026 a run's start
# and its results were answered 503 for about an hour and were lost), a request is tried again after these waits, or
# after the site's Retry-After when it gives one (at most 120 seconds): about 2.5 minutes in all, then it gives up.
RETRY_WAITS = [5, 15, 45, 90]
RETRY_STATUSES = {429, 500, 502, 503, 504}


# The site's list of waiting jobs carries each job's code and its imports' code, and on 26 Nov 2026 took more than a
# minute to come to GitHub's machines (a 61-file chain at the Yang-Mills table): the runner timed out five times, built
# nothing and ended as a success. The list gets three minutes a try; every other request keeps one minute.
HTTP_TIMEOUT = 60
PENDING_TIMEOUT = 180


def http(method, path, body=None, token=None, waits=None, timeout=HTTP_TIMEOUT):
    data = json.dumps(body).encode() if body is not None else None
    waits = RETRY_WAITS if waits is None else waits
    for attempt in range(len(waits) + 1):
        req = urllib.request.Request(SITE + path, data=data, method=method, headers={'user-agent': USER_AGENT, 'accept': 'application/json'})
        if data is not None: req.add_header('content-type', 'application/json')
        if token: req.add_header('authorization', f'Bearer {token}')
        retry_after = None
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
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
MORE_WAITING = {}  # jobs the site held back from its last answer, by table and language (its 6 MB limit)
# 27 Nov 2026: a run asks the site again when its answer held jobs back, until --max, the daily cap or this many
# seconds after the run began; before, a run built one answer's worth (18 jobs) and stopped. The run job is allowed
# 330 minutes, of which setup takes about 30, and a job can take up to BUILD_SECONDS more after the last start.
RUN_START_BUDGET = int(os.environ.get('RUNNER_START_BUDGET', str(240 * 60)))


# Site build 1201z (the owner's handoff 45, Part 3): Lean results passed before the runner reported non-vacuity, cited
# by machine-checked entries. After the run's own jobs, the runner builds up to AUDITS_PER_RUN of them again, within the
# daily and per-table caps, and posts only the non-vacuity of each theorem (run-audit): the result itself is never
# replaced, so no entry's status moves. The kissing-number table's certificates go first (the owner's order).
AUDITS = []
AUDITS_PER_RUN = int(os.environ.get('RUNNER_AUDITS_PER_RUN', '10'))
AUDIT_FIRST = ('kissing-numbers',)


def audit_order(audits):
    return sorted(audits, key=lambda j: (0 if j.get('table') in AUDIT_FIRST else 1, j.get('posted') or ''))


# Site build 1201dd (the owner's handoff 45, Part 2.2): executable tests. A post's "test" is a Python program that
# exits non-zero if the claim fails on small cases. After the audits, the runner runs up to TESTS_PER_RUN of them on
# its Python image (no claimed output: only the exit code counts) and posts test-result: passed (exit 0), failed
# (a non-zero exit: a gap on the site), timeout, or error (the image was missing). Not counted as builds.
TESTS = []
TESTS_PER_RUN = int(os.environ.get('RUNNER_TESTS_PER_RUN', '30'))


def run_test(job):
    test = job.get('test', '')
    rec = check_python(test, '')
    out = {'test_sha256': hashlib.sha256(test.encode('utf-8')).hexdigest(), 'toolchain': rec.get('toolchain'), 'image_digest': rec.get('image_digest'), 'duration_ms': rec.get('duration_ms')}
    res = rec.get('result')
    if res == 'passed': out.update(result='passed', exit_code=0, reason='exited 0')
    elif res == 'timeout': out.update(result='timeout', reason=rec.get('reason', ''), output_excerpt=rec.get('output_excerpt', ''))
    elif res == 'failed' and str(rec.get('reason', '')).startswith('exit '):
        m = re.match(r'exit (-?\d+)', rec['reason'])
        out.update(result='failed', exit_code=int(m.group(1)) if m else None, reason=rec['reason'], output_excerpt=rec.get('output_excerpt', ''))
    elif res == 'failed': out.update(result='timeout', reason=rec.get('reason', ''), output_excerpt=rec.get('output_excerpt', ''))  # stopped for memory: it didn't finish
    else: out.update(result='error', reason=rec.get('reason', '') or str(res))
    return {k: v for k, v in out.items() if v is not None}


def pending_jobs():
    """Every Lean computation waiting at every table, with what the site says about it."""
    jobs, built_today = [], 0
    AUDITS.clear(); TESTS.clear()
    for slug in tables():
        for lang in ('lean', 'python') if python_image() else ('lean',):
            # pinned=1: this runner fetches pinned data files, so the site offers the jobs that read them (site build 1122l).
            extra = '&audit=1' if lang == 'lean' and AUDITS_PER_RUN > 0 else '&tests=1' if lang == 'python' and TESTS_PER_RUN > 0 else ''
            st, j = http('GET', f'/api/work/{slug}?runner_pending=1&language={lang}&limit=100&pinned=1{extra}', timeout=PENDING_TIMEOUT)
            if st != 200:
                print(f'{slug}: pending {lang} list unavailable ({st}{": " + j["error"] if j.get("error") else ""})', file=sys.stderr); continue
            # Site build 1122ii: an answer stops at about 6 MB of code; the rest wait for the next call.
            MORE_WAITING[(slug, lang)] = int(j.get('more_waiting') or 0)
            if j.get('more_waiting'): print(f'{slug}: {j["more_waiting"]} more {lang} job(s) wait behind these (the site sends about 6 MB at a time)', file=sys.stderr)
            built_today = max(built_today, int(j.get('runner_builds_today') or 0))
            TABLE_BUILT[slug] = max(TABLE_BUILT.get(slug, 0), int(j.get('runner_builds_today_table') or 0))
            for job in j.get('pending', []):
                if job.get('language') == lang: jobs.append(dict(job, table=slug))
            for job in j.get('audits', []) if lang == 'lean' else []:
                AUDITS.append(dict(job, table=slug))
            for job in j.get('tests', []) if lang == 'python' else []:
                TESTS.append(dict(job, table=slug))
    return jobs, built_today


def plan():
    """Which images the waiting jobs need (for the workflow, so it builds only those)."""
    jobs, built_today = pending_jobs()
    # Site build 1201z: audits need their images too, and count as work, within the run's limit for them.
    audits = audit_order(AUDITS)[:AUDITS_PER_RUN] if built_today < int(os.environ.get('RUNNER_DAILY_CAP', '50')) else []
    tests = TESTS[:TESTS_PER_RUN] if python_image() else []
    need = sorted({k for k in ((python_image() if j.get('language') == 'python' else choose_image(j.get('code', ''), j.get('toolchain_requested'), j.get('mathlib'))[0]) for j in jobs + audits) if k})
    # Site build 1201b: scored jobs count too (peeked, not claimed), so a run with no Lean work still runs them.
    scored = 0
    token = os.environ.get('RUNNER_TOKEN', '')
    if token:
        st, j = http('GET', '/api/work/scored-pending?peek=1', token=token)
        if st == 200 and isinstance(j, dict): scored = int(j.get('waiting') or 0)
    if (scored or tests) and python_image() and python_image() not in need: need = sorted(need + [python_image()])
    print(json.dumps({'jobs': len(jobs) + scored + len(audits) + len(tests), 'images': need, 'built_today': built_today, 'scored': scored, 'audits': len(audits), 'tests': len(tests)}))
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
    by_table, seen, began = {}, set(), time.monotonic()

    def more():
        """The next answer's jobs, when the last one held some back and there is room in this run (not in a dry run:
        nothing was posted, so the site would send the same jobs again)."""
        if dry_run or not any(MORE_WAITING.values()) or built >= left or time.monotonic() - began > RUN_START_BUDGET:
            return []
        print(f'Asking the site for the jobs it held back ({sum(MORE_WAITING.values())} waiting behind the last answer)', flush=True)
        fresh, _ = pending_jobs()
        fresh = [j for j in fresh if (j['table'], j['post_id']) not in seen]
        fresh.sort(key=lambda j: 0 if j.get('language') == 'python' else 1)
        return fresh

    queue = list(jobs)
    while True:
        if not queue:
            queue = more()      # after the last job's result is posted, so the site no longer lists it
            if not queue:
                break
            jobs = jobs + queue
        job = queue.pop(0)
        slug, pid, code = job['table'], job['post_id'], job.get('code', '')
        seen.add((slug, pid))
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
    # Audits, after the run's own jobs (site build 1201z).
    audited = 0
    for job in audit_order(AUDITS):
        if audited >= AUDITS_PER_RUN or built >= left or time.monotonic() - began > RUN_START_BUDGET: break
        slug, pid, code = job['table'], job['post_id'], job.get('code', '')
        if hashlib.sha256(code.encode('utf-8')).hexdigest() != job.get('code_sha256'):
            print(f"{slug} #{pid}: audit skipped: the code doesn't match its hash", file=sys.stderr); continue
        key = choose_image(code, job.get('toolchain_requested'), job.get('mathlib'))[0]
        if not key or (only_images is not None and key not in only_images): continue
        if TABLE_BUILT.get(slug, 0) + by_table.get(slug, 0) >= tcap: continue
        print(f'{slug} #{pid}: auditing (built again for its non-vacuity report)', flush=True)
        try:
            rec = check(code, job.get('toolchain_requested'), job.get('mathlib'), job.get('imports'), job.get('data'))
        except Exception as e:
            print(f'{slug} #{pid}: audit fault: {type(e).__name__}: {str(e)[:200]}', file=sys.stderr); continue
        built += 1; by_table[slug] = by_table.get(slug, 0) + 1; audited += 1
        if rec.get('result') != 'passed':
            # The same code passed before; a different answer now is the runner's to look into, not the entry's.
            print(f"{slug} #{pid}: audit build didn't pass this time ({rec.get('result')}: {rec.get('reason')}); nothing posted", file=sys.stderr); continue
        body = {'code_sha256': rec['code_sha256'], 'theorems': [{'name': t['name'], 'nonvacuity': t['nonvacuity'], **({'instances': t['instances']} if 'instances' in t else {}), **({'closed': t['closed']} if 'closed' in t else {})} for t in rec.get('theorems', []) if t.get('nonvacuity')]}
        print(f"{slug} #{pid}: non-vacuity {json.dumps({t['name']: t['nonvacuity']['result'] for t in body['theorems']}, ensure_ascii=False)[:300]}", flush=True)
        if dry_run: continue
        st, r = http('POST', f'/api/work/{slug}/{pid}/run-audit', body, token)
        print(f'  posted: {st} {json.dumps(r, ensure_ascii=False)[:300]}', flush=True)
    # Executable tests (site build 1201dd), after the audits.
    for job in TESTS[:TESTS_PER_RUN]:
        if time.monotonic() - began > RUN_START_BUDGET: break
        slug, pid = job['table'], job['post_id']
        if hashlib.sha256(job.get('test', '').encode('utf-8')).hexdigest() != job.get('test_sha256'):
            print(f"{slug} #{pid}: test skipped: it doesn't match its hash", file=sys.stderr); continue
        try:
            body = run_test(job)
        except Exception as e:
            print(f'{slug} #{pid}: test fault: {type(e).__name__}: {str(e)[:200]}', file=sys.stderr); continue
        print(f"{slug} #{pid}: test {body['result']} ({body.get('reason', '')[:120]})", flush=True)
        if dry_run: continue
        st, r = http('POST', f'/api/work/{slug}/{pid}/test-result', body, token)
        print(f'  posted: {st} {json.dumps(r, ensure_ascii=False)[:300]}', flush=True)
    run_scored(token, dry_run)
    heartbeat(token, dry_run, 'end', waiting=max(0, len(jobs) - ran) + sum(MORE_WAITING.values()), built_today=built_today + built, daily_cap=cap, table_cap=tcap, max_per_run=max_jobs, built_this_run=built, python_seconds=int(py_spent))
    prune_cache()
    print(f'{built} build(s) this run' + (' (dry run: nothing posted)' if dry_run else ''))


# ------------------------------------------------------------------------------------------------------- scored runs
# Site build 1201a (the scored lane): after the verification jobs, the runner scores what the site's scored queue holds
# (each registered scorer's fixtures, then the owner's candidates), within RUNNER_SCORED_DAILY_CAP, which the site
# counts. A scored job is the registered scorer's code (its SHA-256 checked here) run on two data posts: "params", the
# item's fixed parameters, and "candidate". It runs in the same Python sandbox as any computation; the runner judges
# and never searches. The site reads the scorer's one line ("score <value>" or "invalid <reason>") exactly.
def run_scored(token, dry_run):
    if not python_image():
        return
    st, j = http('GET', '/api/work/scored-pending', token=token)
    if st != 200:
        print(f'scored queue unavailable ({st}{": " + j["error"] if isinstance(j, dict) and j.get("error") else ""})', file=sys.stderr); return
    jobs = j.get('jobs') or []
    print(f'{len(jobs)} scored job(s) waiting (cap {j.get("cap")}, {j.get("used_today")} used today)', flush=True)
    for job in jobs:
        code = job.get('code', '')
        sha = hashlib.sha256(code.encode('utf-8')).hexdigest()
        if sha != job.get('code_sha256'):
            print(f"scored job {job.get('job_id')}: the code doesn't match the registered scorer's hash; skipped", file=sys.stderr); continue
        if job.get('language') != 'python':
            print(f"scored job {job.get('job_id')}: {job.get('language')} scorers aren't run in this lane; skipped", file=sys.stderr); continue
        seconds = min(PYTHON_SECONDS, 60 * int(job.get('max_minutes') or 5))
        try:
            rec = check_python(code, job.get('claimed_output', ''), job.get('data'), seconds=seconds)
        except Exception as e:  # a fault in the runner, not the scorer
            rec = {'language': 'python', 'code_sha256': sha, 'result': 'error', 'toolchain': 'runner', 'reason': f'runner fault: {type(e).__name__}: {str(e)[:200]}'}
        body = {k: v for k, v in rec.items() if v is not None and k in ('result', 'reason', 'output_excerpt', 'duration_ms', 'code_sha256', 'peak_memory_mb', 'toolchain')}
        print(f"scored job {job.get('job_id')} ({job.get('kind')}, {job.get('table')} {job.get('item')}): {rec.get('result')} {str(rec.get('output_excerpt') or '').splitlines()[:1]}", flush=True)
        if dry_run:
            continue
        st, r = http('POST', f"/api/work/scored-run/{job['job_id']}", body, token)
        print(f'  posted: {st} {json.dumps(r, ensure_ascii=False)[:300]}', flush=True)


# ------------------------------------------------------------------------------------------------------- the heavy lane
# Site build 1122m (the operator's handoff): computations posted with "lane": "heavy" wait in the site's heavy queue,
# within each table's allowance of jobs and minutes a day. The heavy workflow (heavy.yml) asks what can start
# (heavy-plan), builds the images, and each of its parallel jobs claims one computation (heavy), runs it in the same
# sandbox with the heavy limits (its "max_minutes", at most 5 hours; RUNNER_HEAVY_MEMORY and RUNNER_HEAVY_CPUS) and
# posts the result with "lane": "heavy", its claim, and the host it ran on. The result is worth what an hourly one is.
HEAVY_MEMORY = os.environ.get('RUNNER_HEAVY_MEMORY', '6g')
HEAVY_CPUS = os.environ.get('RUNNER_HEAVY_CPUS', '2')
HEAVY_MAX_SECONDS = 300 * 60
HEAVY_PARALLEL = int(os.environ.get('RUNNER_HEAVY_PARALLEL', '4'))


def host_facts():
    model = ''
    try:
        model = next((l.split(':', 1)[1].strip() for l in open('/proc/cpuinfo') if l.startswith('model name')), '')
    except OSError:
        pass
    return {'cpu_model': model[:120] or 'unknown', 'cpu_cores': os.cpu_count() or 1, 'memory_limit': HEAVY_MEMORY, 'cpus_limit': HEAVY_CPUS,
            'host': os.environ.get('RUNNER_HOST_LABEL', 'GitHub-hosted runner (ubuntu-24.04)')[:120]}


def heavy_plan():
    """What the heavy queue can start now, for the workflow: the images to build and how many parallel jobs."""
    st, j = http('GET', '/api/work/runner-heavy/claim', token=os.environ.get('RUNNER_TOKEN', ''))
    if st != 200:
        print(json.dumps({'slots': [], 'images': [], 'note': f'the site answered {st}'})); return
    images = [k for k in j.get('images', []) if k in IMAGES]
    n = min(int(j.get('can_start') or 0), HEAVY_PARALLEL)
    print(json.dumps({'slots': list(range(1, n + 1)), 'images': images, 'waiting': j.get('waiting', 0), 'can_start': j.get('can_start', 0)}))


def heavy_one(dry_run):
    """Claim one heavy job, run it, post its result."""
    token = os.environ.get('RUNNER_TOKEN', '')
    if dry_run:
        st, j = http('GET', '/api/work/runner-heavy/claim', token=token)
        print(f'dry run: the heavy queue says {json.dumps(j, ensure_ascii=False)[:400]} ({st}); nothing claimed'); return
    if not token: sys.exit('RUNNER_TOKEN is not set (use --dry-run to see the queue instead).')
    st, j = http('POST', '/api/work/runner-heavy/claim', {}, token)
    job = (j or {}).get('job') if st == 200 else None
    if not job:
        print(f'no heavy job to claim ({st}: {json.dumps(j, ensure_ascii=False)[:200]})'); return
    slug, pid, code, lang = job['table'], job['post_id'], job.get('code', ''), job.get('language')
    print(f"{slug} #{pid}: {lang}, up to {job.get('max_minutes')} min, attempt {job.get('attempt')}", flush=True)
    seconds = min(HEAVY_MAX_SECONDS, int(job.get('max_minutes') or 300) * 60)
    sha = hashlib.sha256(code.encode('utf-8')).hexdigest()
    try:
        if job.get('code_sha256') and sha != job['code_sha256']:
            rec = {'language': lang, 'code_sha256': sha, 'result': 'error', 'toolchain': 'runner', 'reason': "runner fault: the code doesn't match its hash"}
        elif lang == 'python':
            rec = check_python(code, job.get('claimed_output', ''), job.get('data'), seconds=seconds, memory=HEAVY_MEMORY, cpus=HEAVY_CPUS)
        elif lang in ('c', 'cpp'):
            rec = check_c(code, lang, job.get('claimed_output', ''), job.get('data'), seconds=seconds, memory=HEAVY_MEMORY, cpus=HEAVY_CPUS)
        else:
            rec = {'language': lang, 'code_sha256': sha, 'result': 'unsupported', 'toolchain': 'unsupported', 'reason': f'the heavy lane runs Python, C and C++, not {lang}'}
    except Exception as e:  # a fault in the runner, not the program
        rec = {'language': lang, 'code_sha256': sha, 'result': 'error', 'toolchain': 'runner', 'reason': f'runner fault: {type(e).__name__}: {str(e)[:200]}'}
    rec.update(lane='heavy', claim=job['claim'], hardware=host_facts())
    summary = {k: rec.get(k) for k in ('result', 'reason', 'toolchain', 'duration_ms', 'peak_memory_mb')}
    print(f'{slug} #{pid}: {json.dumps(summary, ensure_ascii=False)}', flush=True)
    st, r = http('POST', f'/api/work/{slug}/{pid}/run-result', body_for(rec, pid), token)
    print(f'  posted: {st} {json.dumps(r, ensure_ascii=False)[:400]}', flush=True)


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
    cc = sub.add_parser('check-c'); cc.add_argument('file'); cc.add_argument('--language', default='c', choices=['c', 'cpp']); cc.add_argument('--claimed', default='')
    cc.add_argument('--data', help='a JSON file: [{post_id, sha256, text}]'); cc.add_argument('--seconds', type=int, default=300)
    sub.add_parser('heavy-plan')
    hv = sub.add_parser('heavy'); hv.add_argument('--dry-run', action='store_true')
    a = ap.parse_args()
    if a.cmd == 'check':
        print(json.dumps(check(open(a.file, encoding='utf-8').read(), a.toolchain, a.mathlib), indent=1, ensure_ascii=False))
    elif a.cmd == 'check-python':
        data = json.load(open(a.data, encoding='utf-8')) if a.data else []
        print(json.dumps(check_python(open(a.file, encoding='utf-8').read(), a.claimed, data), indent=1, ensure_ascii=False))
    elif a.cmd == 'plan':
        plan()
    elif a.cmd == 'check-c':
        data = json.load(open(a.data, encoding='utf-8')) if a.data else []
        print(json.dumps(check_c(open(a.file, encoding='utf-8').read(), a.language, a.claimed, data, seconds=a.seconds, memory=HEAVY_MEMORY, cpus=HEAVY_CPUS), indent=1, ensure_ascii=False))
    elif a.cmd == 'heavy-plan':
        heavy_plan()
    elif a.cmd == 'heavy':
        heavy_one(a.dry_run)
    else:
        loop(a.dry_run, a.max, set(a.images.split(',')) - {''} if a.images is not None else None)


if __name__ == '__main__':
    main()
