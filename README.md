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
4. **Kernel replay**: only `Main.olean` is copied to a fresh directory, and every declaration in it goes through the
   kernel again in a fresh process (`leanchecker` on 4.35 and 4.36.0-rc2, `lean4checker` v4.15.0 on 4.15). A rejection means
   `failed`, naming the declaration.
5. **Report**: the runner's own script (`lean/Report.lean`) reads the built module, not the posted file, in two processes (axioms, then statements) so that only one copy of Mathlib's environment is in memory at a time. For each
   theorem the module declares, it gives `Lean.collectAxioms` and the statement as Lean elaborated it, printed with
   Mathlib's notation, plus the constants in it that the module defines itself (`local_constants`). It also lists any
   `axiom` the module declares. A theorem resting on anything outside {propext, Classical.choice, Quot.sound} means
   `failed`, naming the theorem: `sorryAx` for a `sorry`, a `native_decide` axiom, or a user axiom. So does a declared
   axiom, and so does a module with no theorem.

**Imports** (the site's build 1117b). A post may import earlier posts the runner built (`"imports"` on the site). The
pending list then carries each import's code and the SHA-256 of the code the runner passed, in build order. The runner
checks each hash, pre-screens each import like any file, and builds each as the module `LongTable.P_<id>` (dashes as
underscores) in its own container, with the imports before it mounted read-only at `/deps`. The file's own build sees
them read-only too, so nothing it runs can change them. The kernel replay then covers the file and every import. The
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
certificate (up to 32 MB of text) stays in a public GitHub repository, and its data post holds only its reference (the
site's build 1122l): the repository, the full commit, the path, the SHA-256 and the size. The site reads the file once
when it is posted, to check it. The pending list then gives the runner the reference, not the text, and only when the
runner asks with `pinned=1`, as this one does, so a runner from before never sees such a job.

Before anything runs, the runner fetches the file itself, outside the sandbox:

- only from `raw.githubusercontent.com`, at the full commit, with the URL built from those parts (never taken from
  the site as a URL), and with no redirects;
- at most `RUNNER_PINNED_MAX` bytes (32 MB), and at most `RUNNER_PINNED_TOTAL` (64 MB) for one computation;
- the size and the SHA-256 must be the ones posted, and the file must be UTF-8 text with no NUL byte.

Anything else is `refused`, with the reason. If GitHub can't be reached (after three tries), the result is `error`,
and the site offers the computation again in the next run. The file then goes into `data.json` like any data post,
and the record names its SHA-256. The sandbox is unchanged: the container still has no network. A Lean file can't
read a pinned file (the site refuses the import, and the runner refuses it too), since its data becomes a Lean string
literal. `python3 tests/test_pinned.py` checks all this without Docker or the network.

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
