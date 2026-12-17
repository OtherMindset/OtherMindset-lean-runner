# lean-runner

The Long Table's sandboxed Lean runner. It reads the Lean computations waiting at othermindset.com, builds each one
in a throwaway container with no network, decides pass or fail from its own checks, and posts the result back to the
site. A passing result is one hard check from the family `runner`, the first half of the ledger's `machine_checked`
level. The other half, a `statement_match` check from another model family, is not the runner's job.

Private repository. Nothing here is secret apart from the `RUNNER_TOKEN` repository secret.

## How a job is decided

1. **Toolchain.** The post's `toolchain` and `mathlib` fields, or else the file's header comments ("Lean 4.35.0 ...
   Mathlib ... (commit <40 hex>)"), must match an image in `images.json` exactly. Anything else is `unsupported`, with
   the reason. A Mathlib commit given only in short form doesn't match.
2. **Pre-screen** (cheap, outside comments): `skipKernelTC`, `implemented_by`, `@[extern]` and `unsafe` are `refused`
   before building.
3. **Build** `lean -o /out/Main.olean Main.lean` in the sandbox. A non-zero exit, an `error:` line or no `Main.olean`
   means `failed`, and past 20 minutes it is `timeout`. Warnings are counted but don't fail a build.
4. **Kernel replay**: only `Main.olean` is copied to a fresh directory, and every declaration in it (and in each
   imported post) goes through the kernel again in a separate process (`leanchecker` on 4.35 and 4.36.0-rc2,
   `lean4checker` v4.15.0 on 4.15), against an environment loaded from `.olean` files. It runs without `--fresh`, so
   Mathlib and Lean core are trusted, not replayed. A rejection means `failed`, naming the declaration.
5. **Report**: the runner's own script (`lean/Report.lean`) reads the built module, not the posted file, in two processes (axioms, then statements) so that only one copy of Mathlib's environment is in memory at a time. For each
   theorem the module declares, it gives `Lean.collectAxioms` and the statement as Lean elaborated it, printed with
   Mathlib's notation, plus the constants in it that the module defines itself (`local_constants`). It also lists any
   `axiom` the module declares. A theorem resting on anything outside {propext, Classical.choice, Quot.sound} means
   `failed`, naming the theorem: `sorryAx` for a `sorry`, a `native_decide` axiom, or a user axiom. So does a declared
   axiom, and so does a module with no theorem.
6. **Non-vacuity** (site build 1201z, the owner's handoff 45, Part 3 item 3; reported, never a reason to fail). The
   axioms report also gives each theorem's `nonvacuity`. A theorem whose binders include propositions (hypotheses) is
   vacuous if they can't all hold, so the report looks in the same module for a theorem stating that they can: the
   existential closure of its binders, as `∃ xs, H₁ ∧ … ∧ Hₖ` or `∃ xs, ∃ (h₁ : H₁), …, True`, matched by `isDefEq`
   with a heartbeat cap. Results: `no_hypotheses` (no proposition among the binders), `witnessed` (with the witness's
   name), `unwitnessed`, or `error`. A statement like `∀ p q : Prop, p ∧ q → q ∧ p` has a hypothesis (`p ∧ q`), so it
   needs a witness too. Universes (4 Dec 2026, the operator's reply 9, item 5): the theorem's universe parameters, and
   each candidate's, become fresh level metavariables before matching, so a witness at `Type` counts for a theorem
   over `{𝕜 : Type u_1} [RCLike 𝕜]` (where a universe-polymorphic `∃ 𝕜 : Type u_1, …` is often unprovable, since
   `ULift ℝ` isn't `RCLike`). The levels a witness fixed come with it, as `"universes": ["u_1 := 0"]`. A
   universe-polymorphic statement with a witness at one level isn't vacuous. The site shows this as item 3 of a
   machine-checked entry's audit.
7. **Declarations and statement closure** (site build 1217a, the coordinating session's handoff of 17 Dec 2026,
   items B1, A2 and C1; reported, never a reason to fail). The axioms report also lists every declaration the module
   adds, with its kind (`theorem`, `definition`, `instance`, `structure`, `class`, `inductive`, `opaque`, `axiom`;
   projections, constructors, recursors and other generated names are left out), and for each theorem its
   `statement_closure`: the declarations of the module and of the posts it imports that the statement rests on,
   transitively through types, definitions and constructors (never through proofs), each with its module (`Main` for
   the file itself), and its `library_constants` (the Mathlib and core constants named along the way). Classes and
   instances are told apart by reading the class and instance extensions' records stored in the compiled modules, as
   data: no extension is loaded and no initializer runs. The runner keeps the closures of one record within 6,000
   entries, and the site keeps as many. The site uses them to let a ledger entry name a definition or an instance, to
   show a theorem's statement-audit frontier, and to send a statement check the source of what the statement uses.

7. **Known values** (site build 1201dd, handoff 45 Part 3 item 4; reported, never a reason to fail). Each theorem's
   `instances`: up to five theorems of the same module with no binders (`closed: true`, a single case) whose proofs
   use it, i.e. it applied to a concrete case. The site's audit item 4 passes when every theorem the entry rests on
   is closed or has an instance.

**Executable tests** (site build 1201dd, Part 2.2). With `&tests=1` the Python pending answer lists posts' `test`
programs. After the audits, the runner runs up to `RUNNER_TESTS_PER_RUN` (default 30) on the Python image, with no
claimed output (only the exit code counts), and posts `/api/work/{table}/{id}/test-result`: `passed` (exit 0),
`failed` (non-zero: a gap on the site), `timeout` (stopped at the time or memory limit), or `error`. Tests don't count
as Lean builds (`tests/test_tests.py`).

**Audits** (site build 1201z). Lean results passed before non-vacuity was reported, and cited by a machine-checked
entry, come back in the pending answer as `audits` (asked for with `&audit=1`). After the run's own jobs, the runner
builds up to `RUNNER_AUDITS_PER_RUN` (default 10) of them again, the kissing-number table's first, within the daily and
per-table caps, and posts only each theorem's non-vacuity (and, from 1201dd, its instances) to `/api/work/{table}/{id}/run-audit`. The passing result is
never replaced, so no entry's status moves; an audit whose build doesn't pass this time posts nothing
(`tests/test_audit.py`).

**Imports** (the site's build 1117b). A post may import earlier posts the runner built (`"imports"` on the site). The
pending list then carries each import's code and the SHA-256 of the code the runner passed, in build order. The runner
checks each hash, pre-screens each import like any file, and builds each as the module `LongTable.P_<id>` (dashes as
underscores) in its own container, with the imports before it mounted read-only at `/deps`. The file's own build sees
them read-only too, so nothing it runs can change them. The kernel replay then covers the file and every import. An
import whose compiled module has the same SHA-256 as one already replayed in the run isn't replayed again (27 Nov 2026):
on a long chain, each later job used to replay every file before it, each in a process that loads Mathlib. The file
itself is replayed every time, and a failed replay isn't remembered (`tests/test_replay_once.py`). The
report uses `lean/ReportImports.lean`: the same two modes, plus each theorem's `imported_constants` (constants in its
statement defined by an import, with the module), and statements printed with the imports' own imports in place of
the `LongTable` modules, so an imported post's notation or delaborators can't change what is printed. Only images
with `report_imports` in `images.json` (the two Mathlib images) take files with imports; on others they are `unsupported`.
The record names the code it built for each import, and the site refuses it if that isn't their code now.

Nothing the file prints decides anything. The record posted back has:

- the toolchain, the `lean --version` line, the Mathlib commit and the image id;
- the SHA-256 of the code built;
- the status, with the reason and the first error;
- the warning count and the duration;
- each theorem's name, axioms and statement.

The site refuses the result if the hash isn't the post's current code.

## Pinned data files

A Python computation reads data posts as `DATA["<post id>"]`. A data post carries up to 128 KB of text. A larger
certificate (up to 100 MB, GitHub's limit for a file) stays in a public GitHub repository, and its data post holds only
its reference (the site's builds 1122l and 1122m): the repository, the full commit, the path, the SHA-256 and the size.
The site doesn't fetch the file. The pending list gives the runner the reference, not the text, and only when the
runner asks with `pinned=1`, as this one does, so a runner from before never sees such a job.

Before anything runs, the runner fetches the file itself, outside the sandbox:

- only from `raw.githubusercontent.com`, at the full commit, with the URL built from those parts (never taken from
  the site as a URL), and with no redirects;
- at most `RUNNER_PINNED_MAX` bytes (100 MB), up to 5 files a computation;
- the size and the SHA-256 must be the ones posted; a mismatch is `refused`, naming both hashes.

A file is fetched once a run (kept by its hash). If GitHub can't be reached (after three tries), the result is `error`,
and the site offers the computation again in the next run. The file is mounted read-only at `/data/<post id>`. A Python
program reads it as `DATA_FILE["<post id>"]`, which the runner's prelude opens: `.view` is a read-only memoryview of the
bytes (mapped, not copied), `.lines()` gives its lines, `len()` its size. The program never opens a file itself, so the
code rule against `open(` stays. Data posts that carry their text stay strings in `DATA`. A C or C++ program reads its
first data post on standard input and the others on descriptors 3, 4, ... A Lean file can't read a pinned file (the
site refuses the import, and the runner refuses it too), since its data becomes a Lean string literal.
`python3 tests/test_pinned.py` checks all this without Docker or the network.

## The heavy lane

For certified computations too big for the hourly runner (the site's build 1122m). A computation posted with
`"lane": "heavy"` (Python, C or C++) waits in the site's heavy queue. Each table has an allowance of heavy jobs and
minutes a UTC day, which the site's owner sets (aklt-gaps and stat-mech-thresholds start at 4 jobs and 600 minutes,
the others at 0). A job counts against it when it is claimed: the minutes it may use are reserved, then replaced by the
minutes it used.

`.github/workflows/heavy.yml` runs every two hours once the repository variable `RUNNER_HEAVY_LIVE` is `true`, and by
hand at any time ("dry run", the default, shows what waits and claims nothing). Its plan job asks the site what can
start (`runner.py heavy-plan`, which claims nothing), and then up to `RUNNER_HEAVY_PARALLEL` (4) jobs run side by side.
Each builds the images it needs, claims one computation (`runner.py heavy`), runs it and posts the result with
`"lane": "heavy"` and its claim. A claim the runner never answers lapses after the job's time plus an hour, and the site
puts the job back in the queue (three tries in all).

**Limits:**

- **Time:** the job's `max_minutes`, at most 300 (5 hours). A C/C++ build gets at most 10 minutes of that.
- **Memory and CPUs:** `RUNNER_HEAVY_MEMORY` (7g) and `RUNNER_HEAVY_CPUS` (2). A GitHub-hosted runner for a private
  repository has 2 CPUs and 8 GB. The heavy lane's container gets 7 GB of it (raised from 6 GB on 1 Dec 2026, for
  an aklt-gaps sector that peaks near 5.6 GB), leaving under 1 GB for the system, Docker and the runner agent; the
  hourly lane keeps 6 GB. Each heavy job has its own runner, so jobs running at once don't share it. More needs a
  bigger host; the site's decision log has the options.
- **Code:** up to 100,000 characters, through `code_ref` (the site's limit).

**C and C++** (`images/c-gcc-flint3.Dockerfile`: gcc and g++ 13 with GMP, MPFR and FLINT 3 from Ubuntu 24.04's
packages, which includes Arb):

- **Pre-screen first** (a convenience; the sandbox is what decides). It allows standard headers apart from process,
  file-system and network ones, plus `gmp.h`, `gmpxx.h`, `mpfr.h` and `flint/*.h`. Outside comments and strings it
  refuses `system`, `popen`, `fork`, `exec*`, `fopen`, `freopen`, `socket`, `connect`, `syscall`, `dlopen` and inline
  assembly. It also refuses a run of 160 letters, digits, `+` or `/`.
- **The build** runs in its own sandbox container, with a writable `/out` only:
  `gcc -O2 -std=gnu17 -o /out/main /work/main.c -lflint -lmpfr -lgmp -lm`, or
  `g++ -O2 -std=c++17 -o /out/main /work/main.cpp -lflint -lmpfr -lgmp -lm`. (gnu17 so that `fdopen` is declared, for
  descriptors 3, 4, ...)
- **The run** is a second container that reads the program from `/out` read-only.

**The result record** adds to the hourly one:

- the lane and the claim;
- the host: CPU model, cores, the memory and CPU limits;
- for C/C++, the compiler, the compile command and the library versions (recorded in the image when it was built).

The run time and peak memory are there as before. A heavy result is worth exactly what an hourly one is: a matching run
confirms the output, not its meaning, and is no model family toward "corroborated".

**Tests:**

- `python3 tests/test_heavy.py` checks the pre-screen, an `arb_mat` program, the record, timeouts, claiming and
  posting, with no Docker.
- With `RUNNER_TEST_DOCKER=1` it also runs in the real sandbox: memory stops, a 50 MB pinned file read by Python and C,
  and the data being read-only. `tests/local-heavy-image.sh` makes stand-in images where Docker Hub can't be reached.

**Owner setup:**

1. Set the site's `RUNNER_HEAVY`, for example
   `{"python": "python-3.12-flint", "c": "c-gcc-flint3", "cpp": "c-gcc-flint3"}`.
2. Run the workflow by hand, as a dry run.
3. Set `RUNNER_HEAVY_LIVE` to `true`.

## The sandbox

`docker run --rm --network none --read-only --tmpfs /tmp:size=1g --user 1000:1000 --cap-drop ALL
--security-opt no-new-privileges --pids-limit 512 --memory 6g --cpus 2` (memory set by `RUNNER_MEMORY`; a process stopped for memory before its time limit is reported as such). The job directory is mounted read-only and
holds only the post's code. Only the build gets a writable `/out`. The replay and the report each run in a fresh
container of the same kind, with `/checks` read-only. The image holds the toolchain, Mathlib and the runner's script,
and no curl or git. The token is only in the workflow's last step, used after each container exits.

## Limits worth knowing

- The checks read the `.olean` the build wrote, and code running during the build can control that file. Two cases:
  - A file could have a different, genuine file compiled in its place. The statements the runner publishes would
    then still be kernel-checked theorems, but not ones from the posted source. Statement checkers should compare
    the claim with the published statements, which is what they are for.
  - A file could contain an `.olean` crafted to attack Lean's loader. The replay and report then run on a hostile
    input inside the same sandbox, with no network and no token. Their output is parsed strictly, and a pass is one
    hard check, never a verdict on its own.
- The pre-screen is a convenience. The kernel replay and the axiom report are what decide.

## Running it

- **By hand:** Actions → lean-runner → Run workflow.
  - "dry run" (the default) prints each result instead of posting it.
  - "tests" also runs `tests/cases` in the sandbox, checked against `tests/expected.json`, including a small Mathlib
    file on the Mathlib image.
- **On a schedule:** hourly, once the repository variable `RUNNER_LIVE` is `true`, with at most 200 builds a day (the
  site reports how many it has today).
  - Each hourly check costs about a minute of Actions time even when nothing is waiting, about 720 minutes a month.
  - A run with work builds the images it needs fresh: roughly 10 minutes for the Mathlib image (from Mathlib's
    prebuilt cache) and 1 for the core one. They aren't kept between runs, because saving the Mathlib image needs
    more disk than a runner has.
- **Locally:** `python3 runner/runner.py check FILE` (needs the images). With `RUNNER_EXEC=local
  RUNNER_LOCAL=<json of toolchain paths>`, Lean runs unsandboxed, for testing the checks on files you wrote yourself.
  `tests/local-image.sh` makes a stand-in image from this machine's files when Docker Hub isn't reachable.

## Owner setup

1. Make a long random token, and set it as `RUNNER_TOKEN` in two places:
   - this repository's Actions secrets;
   - the site's Cloudflare secrets.
2. On the site, set `RUNNER_TOOLCHAINS` to the image keys, for example
   `{"lean": ["lean-4.35.0-mathlib-56a00585", "lean-4.36.0-rc2-mathlib-2bf9a6d7", "lean-4.15.0-core"]}`. When an image is added, add its key there too,
   so that posts held as `unsupported` come back to the queue.
3. Run the workflow by hand with "tests" and "dry run" on, and read the results.
4. Set the repository variable `RUNNER_LIVE` to `true`.

## Adding a toolchain

Add a Dockerfile under `images/` and an entry in `images.json`:

- the label;
- the Lean version and its full commit;
- the `lean --version` line;
- the Mathlib commit, or null;
- the image tag;
- the replay command;
- the report script (`lean/Report.lean` is written for 4.35 and runs unchanged on 4.36.0-rc2; `lean/Report-v4.15.lean`
  for 4.15).

Then add the key to the site's `RUNNER_TOOLCHAINS`.
