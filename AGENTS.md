# Guidance for AI coding agents

Conventions for working in a project generated from this template (a Lean 4 formalization of
a paper with a LeanArchitect blueprint). They apply to humans too. The user-facing
documentation is `README.md` (development, Japanese) and `README.public.md` (public, English).

## Workflow and documents

- `PLAN.md`: the formalization plan (paper structure, module layout, milestones, design
  decisions). `PROGRESS.md`: a dated log of what was done, what was found and what is next.
  `SUMMARY.md`: the current state of the formalization (statements, deviations from the paper,
  sizes). `ToDraft.md`: corrections and generalizations found during the formalization that
  have to be written back into the manuscript. Keep them up to date; the parent agent updates
  them and reviews, subagents formalize.
- Work per module with subagents: one agent per file set, never two agents on the same file
  (avoids conflicting edits). Give each agent the LaTeX of the target statements, the Mathlib
  names to use, the naming conventions and the requirement that the build passes.
- Iterate with `lake env lean <file>` on the file being edited, and finish with
  `lake build <module>` (then `lake build` for the whole library before committing).
  When a RIKYU build session is available (see below), run these on RIKYU with
  `./script/rikyu.sh lean <file>` and `./script/rikyu.sh build [<module>]`.
- `00note/` (notes, prompts) and `00data/` (reference texts) are private: they are ignored
  by `.publishignore` and must never be published or committed to the public repository.

## Blueprint annotations

- Every definition and theorem gets `@[blueprint "label" (statement := /-- LaTeX -/)]`.
  Labels are the paper's `\label`s (`thm:bv`, `def:covering`, ...); the chapter structure of
  `blueprint/src/content.tex` follows the paper. Dependencies (`\uses`) are inferred; add
  `uses :=` / `proofUses :=` only when needed.
- Proof steps are docstrings inside the tactic proof (`/-- Step ... -/`); they become the
  proof sketch shown in the blueprint.
- Inside the blueprint LaTeX, escape underscores in backticked code spans (`` `foo\_bar` ``):
  the PDF build fails on a bare `_`. Never write `-/` inside a docstring (it closes it).
- Macros of the paper used in statements are defined in `blueprint/src/macros/common.tex`
  (`\providecommand`), for both the web and the PDF version.
- `relaxedAutoImplicit = false` is set in `lakefile.toml`: declare every variable.

## Correctness

- Never introduce axioms. The target for every main theorem is
  `#print axioms` = `propext, Classical.choice, Quot.sound`, and no `sorry` at the end.
- Lean gotchas met in practice (add hypotheses rather than trusting the literal statement):
  - the Bochner integral of a non-integrable function is `0`: add integrability hypotheses to
    statements with integrals on the right-hand side (e.g. Dudley integrals);
  - `iSup` / `sSup` of an unbounded (or empty) real family is `0`: add `BddAbove` (and
    `Nonempty`) hypotheses to statements with suprema;
  - distances on non-compact spaces are best taken `ℝ≥0∞`-valued (`edist`, `⨆ x, edist ..`);
  - Mathlib's internal covering numbers are not monotone in the set; use external covering
    numbers or `coveringNumber_subset_le`-style lemmas when monotonicity is needed.
- Statements are copied from the paper as faithfully as possible; when a statement is false
  as written, fix the Lean statement and record the change in `ToDraft.md`.

## Module layout

- Separate definition modules (`Defs`, `Setting/*`, ...) from theorem modules, so that the
  paper's statements can be written by importing definitions only. This is what makes a
  Comparator challenge possible (see below).
- General-purpose lemmas that belong upstream go to `ToMathlib/` (Mathlib material) and
  `ToFoML/`-style directories (material for a dependency library), independent of the
  project's other modules, so that they can be upstreamed later.
- The root module `<LibName>.lean` imports every module; `blueprint/src/content.tex` inputs
  every module with `\inputleanmodule{...}`.

## Comparator

Introduce [Comparator](https://github.com/leanprover/comparator) at the end of the
development: `comparator/Challenge.lean` states the paper's theorems with `sorry`, importing
only definition modules; `comparator/Solution.lean` proves them by the library theorems;
`comparator/config.json` lists the theorem names and the permitted axioms. Run
`./script/comparator.sh` (tools in `../comparator-tools/`, see `README.md`) and record the
result on `home_page/comparator.html` (the certificate page linked from the home page) and in
`comparator/README.md`. When a library statement changes, change the challenge, never the
library to fit the challenge.

## RIKYU

The project can use the RIKYU supercomputer for Lean builds and for automated proof
attempts with RIKYU's generative AI service. Account-specific values (host, user, project
ID, remote paths, measured timings) are private and live in `00note/rikyu.md` and
`00note/rikyu.env`; the scripts under `script/` contain none of them.

- Roles. The local orchestrator designs definitions and statements, splits proofs into
  small lemmas, reviews and commits. Local subagents formalize per module and read long
  logs. RIKYU compute nodes build the library and check candidate proofs in parallel.
  RIKYU's generative AI (OpenAI-compatible API) runs a generate, verify, repair loop on
  declarations whose proof is `sorry` (the statement is fixed; only the proof is written).
- Rules.
  - No heavy work on the login node: builds, `lake exe cache get`, Lean checks and the
    worker run in Slurm jobs on compute nodes. The login node only hosts the tmux driver.
  - Never build Mathlib from source; the job aborts if `lake exe cache get` fails.
  - Before every billable job, tell the user the worst-case cost (GPUs x time limit x
    price) and get approval. A run above the budget cap in `00note/rikyu.env` is refused.
  - Drivers run inside tmux on RIKYU, so a dropped local connection does not stop a run.
  - Everything of this project lives under one remote base directory; job and tmux names
    start with `lsp-`. Do not touch other tasks of the same account.
  - Secrets (API key, ssh notes) are in `localdata/` (git-ignored). The key is only ever
    sent to RIKYU's own API host.
- Commands (`./script/rikyu.sh --help`).
  - `push` copies the committed state (`git archive HEAD`) and `script/rikyu/` to RIKYU;
    uncommitted edits never reach RIKYU. `key-install` installs the API key there.
  - `smoke [--yes]` runs the end-to-end test (toolchain, cache, build, API, toy target).
  - `worker start (--discover | --targets FILE) [--models ...] [--attempts K]
    [--parallel P] [--gpus N] [--time HH:MM:SS] [--yes]` starts a proof session. Without
    `--yes` it only prints the plan and the worst-case cost.
  - `session start [--yes]` keeps the repository staged on a compute node; then
    `build [Module]` and `lean File.lean` sync the working tree (uncommitted edits
    included) and run `lake build` / `lake env lean` there. Use these instead of running
    `lake` on a weak local machine. The session ends after 25 idle minutes.
  - `status`, `tail` show progress (Slurm state, phase timings, per-target table, cost so
    far). On RIKYU itself: `bash <base>/scripts/status.sh` and `tmux attach -t lsp-<RUN>`.
  - `fetch` copies results to `.rikyu/runs/<RUN>/` (not tracked); `apply RUN TARGET`
    splices an accepted proof into the source file; `cancel` stops our jobs only.
- Accepted proofs are checked on RIKYU (`lake env lean`, no `sorry`, axioms within
  `propext, Classical.choice, Quot.sound`), but review them and run `lake build` locally
  before committing. Every attempt is logged in `attempts.jsonl` (research data).

## Commits and publishing

- Commit small and often, with English messages, each ending with
  `Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>`.
- Publishing: `./script/generate.sh` (with the PDF) builds `site/`;
  `./script/publish-code.sh` pushes a snapshot of `HEAD` to the public repository, with
  `README.public.md` as its `README.md`; `./script/publish-page.sh` pushes `site/` to the
  `gh-pages` branch. Keep `README.public.md`, `LICENSE`, `comparator/` and
  `home_page/comparator.html` up to date before publishing.
