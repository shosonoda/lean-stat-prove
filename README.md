# Statistical Provability

<p align="center"><a href="https://github.com/shosonoda/lean-stat-prove/actions/workflows/ci.yml"><img alt="CI" src="https://img.shields.io/github/actions/workflow/status/shosonoda/lean-stat-prove/ci.yml?branch=main&amp;label=CI&amp;style=flat-square"></a> <a href="https://lean-lang.org/"><img alt="Lean v4.35.0" src="https://img.shields.io/badge/Lean-v4.35.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/leanprover-community/mathlib4/tree/v4.35.0"><img alt="Mathlib v4.35.0" src="https://img.shields.io/badge/Mathlib-v4.35.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/hanwenzhu/LeanArchitect/tree/v4.35.0"><img alt="LeanArchitect v4.35.0" src="https://img.shields.io/badge/LeanArchitect-v4.35.0-0f4c81.svg?style=flat-square"></a> <a href="https://arxiv.org/abs/2602.10538"><img alt="arXiv 2602.10538" src="https://img.shields.io/badge/arXiv-2602.10538-b31b1b.svg?style=flat-square"></a> <a href="LICENSE"><img alt="Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg?style=flat-square"></a></p>

<!-- This file becomes README.md of the public repository (./script/publish-code.sh).
     Replace the placeholders: the description below, the "What is formalized" table,
     the citation, and the arXiv identifier (./script/init.sh --arxiv 2602.10538). -->

LeanStatProve is a **Lean 4** formalization of the paper *Statistical Provability*
([arXiv:2602.10538](https://arxiv.org/abs/2602.10538)). Describe here, in a paragraph, what the
paper proves and what the formalization covers. The formalization is built on **Mathlib**.

**Start with the [Blueprint](https://shosonoda.github.io/lean-stat-prove/blueprint/).**
It is a mathematical guide with definitions, theorem statements, proofs and links to the Lean
code; the [dependency graph](https://shosonoda.github.io/lean-stat-prove/blueprint/dep_graph_document.html)
shows what depends on what, and a [PDF version](https://shosonoda.github.io/lean-stat-prove/blueprint.pdf)
is available. The [Comparator certificate](https://shosonoda.github.io/lean-stat-prove/comparator.html)
records the latest machine check that the paper's theorems are proved from the standard axioms only.

**Paper (Lean extended version).** [`paper/why-agentic-theorem-prover-works-lean-extended.pdf`](paper/why-agentic-theorem-prover-works-lean-extended.pdf)
is the ICML 2026 camera-ready paper ([PMLR 306:115304-115321](https://proceedings.mlr.press/v306/sonoda26a.html))
revised with the corrections and extensions found during this formalization; the changes are highlighted
in color, and its appendix maps each result to its Lean declaration.

## What is formalized

Every statement of the paper listed below is proved in Lean. The library contains **no `sorry`**,
and the main theorems depend only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound` (checked with `#print axioms` and, independently, by
[Comparator](#comparator-certificate)).

| Paper | Content | Lean modules (`LeanStatProve/`) | Status |
| --- | --- | --- | --- |
| Sec. 1 | Setting: definitions and basic lemmas | `Defs` | definitions |
| Sec. 2, Theorem 1 (`thm:double-even`) | The double of a natural number is even | `Basic` | proved |

### Learning from proofs with reuse: copies are free, context is not

How many training theorems does a learner need to prove a theorem of depth `d` whose subgoals are
reused? On an explicit family of theorems, with `n` possible components, the modules below prove
matching lower and upper bounds. The number of copies of a subgoal in the inlined proof does not
change the number of training theorems. What matters is the context that the learner sees together
with the active subgoal: about `n ^ d` theorems are necessary and sufficient if it sees the whole
goal as an opaque token, and about `(n / d) log d` are sufficient if it sees the active subgoal alone.

| Content | Main theorems | Lean module (`LeanStatProve/Hier/`) |
| --- | --- | --- |
| The family, inlined proofs, randomized equivariant learners (definitions) | | `Setting/Inlined` |
| Copies do not change the number of theorems; lower bounds for learners that see whole goals or windows of the context | `copies_threshold`, `recurrence_bound`, `opaque_threshold`, `opaque_general`, `window_success_le` | `InlinedSeparation` |
| Sufficient numbers of theorems and the exponential ratio | `goal_threshold`, `local_threshold`, `separation_ratio`, `window_threshold` | `InlinedUpper` |
| One success guarantee for flat and hierarchical provers, and the ratio of the certified numbers of proofs | `guarantee_kinds`, `certified_number`, `certified_ratio` | `Guarantee` |
| Lower bound on the log-loss at goals that do not occur in the training data | `logloss_ge`, `logloss_no_recurrence_ge` | `LogLoss` |
| Every learner is permutation-equivariant if the goals are shown through a random code | `isRandomEquivariant_coded`, `coded_opaque_threshold` | `RandomCode` |

These modules are not yet part of the blueprint and of the Comparator certificate.

### Deviations from the printed manuscript

List here the differences between the Lean statements and the paper (added hypotheses,
explicit constants, adopted generalizations, cited results taken as hypotheses). Each blueprint
node states its hypotheses in full; consult it when reusing a result.

## Building the Lean project

The project uses Lean `v4.35.0` (`lean-toolchain`). Mathlib and LeanArchitect are pinned in
`lakefile.toml` and `lake-manifest.json` to the revisions shown in the badges above.

Install Lean with [elan](https://github.com/leanprover/elan), then run:

```bash
git clone https://github.com/shosonoda/lean-stat-prove.git
cd lean-stat-prove
lake exe cache get   # Mathlib build cache
lake build
```

To inspect a statement interactively, open the clone in VS Code with the Lean 4 extension and
create a scratch file, for example:

```lean
import LeanStatProve.Basic

#check LeanStatProve.double_even
#print axioms LeanStatProve.double_even
```

## Blueprint

The blueprint is generated from the Lean sources: every declaration carrying a
[LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) `@[blueprint]` annotation becomes a
node, with its LaTeX statement and proof sketch taken from the annotation and the `\uses`
dependencies inferred from the constants occurring in the statement and proof.

```bash
lake build :blueprint            # extract the LaTeX into .lake/build/blueprint/
pip install -r requirements.txt  # leanblueprint (needs graphviz and pygraphviz)
leanblueprint web                # blueprint/web/
leanblueprint pdf                # blueprint/print/print.pdf (needs TeX Live)
lake exe checkdecls blueprint/lean_decls
```

`./script/generate.sh` runs all of the above (`--no-pdf` skips the PDF, `--serve` starts a local
server) and assembles the project page in `site/`. `blueprint/src/content.tex` holds the chapter
structure and pulls in the extracted nodes with `\inputleanmodule{...}`.

## Comparator certificate

[Comparator](https://github.com/leanprover/comparator) certifies that the paper's theorems are
proved from the standard axioms only. The directory `comparator/` contains:

- `Challenge.lean`: one theorem per paper label, each stating a result of the paper with the
  proof replaced by `sorry`, importing only the definition modules of the library;
- `Solution.lean`: the same statements proved by the corresponding library theorems;
- `config.json`: the theorem names and the permitted axioms `propext`, `Quot.sound`,
  `Classical.choice`;
- `README.md`: the mapping paper label -> challenge theorem -> library declaration.

Comparator checks that each listed theorem has, in `Solution`, exactly the statement given in
`Challenge` (every constant occurring in the statement is identical in both environments), that
its proof uses only the permitted axioms, and that Lean's kernel accepts the exported solution.

```bash
# once: Comparator and lean4export (for this project's Lean version) in ../comparator-tools/
mkdir -p ../comparator-tools && cd ../comparator-tools
git clone https://github.com/leanprover/comparator.git && (cd comparator && lake build comparator)
git clone --branch v4.35.0 https://github.com/leanprover/lean4export.git lean4export-v4.35.0 && (cd lean4export-v4.35.0 && lake build)
cd -
./script/comparator.sh   # about a minute; the last line should read "Your solution is okay!"
```

The tool locations can be overridden with `COMPARATOR_TOOLS`, `COMPARATOR_BIN`,
`COMPARATOR_LEAN4EXPORT` and `COMPARATOR_LANDRUN` (on Linux, `landrun` is used automatically
when available; otherwise Comparator's `fake-landrun` shim is used). The latest result is
recorded on the [Comparator certificate page](https://shosonoda.github.io/lean-stat-prove/comparator.html).

## Repository layout

- `LeanStatProve/`: the formalization
- `blueprint/src/`: leanblueprint sources (`content.tex`, `web.tex`, `print.tex`, macros)
- `comparator/`: Comparator challenge, solution and configuration
- `home_page/`: the static project page
- `script/`: `generate.sh` (blueprint and site), `comparator.sh`
- `.github/workflows/`: CI (build, blueprint extraction, `checkdecls`) and GitHub Pages deployment

## Citation

```bibtex
@article{key,
  title   = {Statistical Provability},
  author  = {Sho Sonoda},
  journal = {arXiv preprint arXiv:2602.10538},
  year    = {2026},
  url     = {https://arxiv.org/abs/2602.10538}
}
```

## License

Apache-2.0; see [LICENSE](LICENSE).
