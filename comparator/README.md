# Comparator certificate

This directory holds a [Comparator](https://github.com/leanprover/comparator)
challenge/solution pair certifying that the theorems of the papers, and the extensions beyond
them proved in this project, are proved in the library `LeanStatProve` from the standard
axioms only. It covers two parts:

* **Part I**, the statistical-prover paper (namespace `LeanStatProve`, definitions in
  `LeanStatProve/Setting/`): 28 theorems (18 of the paper, 10 beyond it);
* **Part II**, the hierarchical-prover paper (`LeanStatProve/Hier/`, definitions in
  `LeanStatProve/Hier/Setting/`): 46 theorems. **Part II is unpublished**: see the note under
  "Latest result".

The files:

* `Challenge.lean` states every theorem (one `theorem` per paper label or result, all in
  `namespace LeanStatProve.Challenge`) with the proof replaced by `sorry`. It imports
  **only the definition modules** of the library:
  `LeanStatProve.Setting.{VerifierSystem, Learning, Truncation, Extensions}` (Part I) and
  `LeanStatProve.Hier.Setting.{Decision, GoalSystem, Context, Certificate, Equivariant,
  GraphPrice, ContextGeneral, Doob, Representation}` (Part II). These modules import only each other,
  Mathlib and LeanArchitect (the `@[blueprint]` attribute); no theorem module is in the
  import closure. Everything in the import closure of the challenge is the trusted
  "vocabulary" of the certificate.
* `Solution.lean` imports the whole library and proves each challenge statement by the
  corresponding library theorem.
* `config.json` lists the theorem names and the permitted axioms
  `propext`, `Quot.sound`, `Classical.choice`.

Comparator checks that each listed theorem has, in `Solution`, exactly the statement given in
`Challenge` (all constants occurring in the statement are identical in both environments)
and that its proof uses only the permitted axioms. Each challenge statement is copied verbatim
(binders, implicitness, hypothesis order, universe levels) from the library theorem; each
`section` reproduces the context of the theorem in its source module (the enclosing
namespaces as `open` lines, the `open` and `variable` lines in scope, and the `omit ... in` /
`set_option ... in` / `open ... in` lines attached to the theorem), so both files elaborate
to identical kernel terms.

Both files are **generated** from the library by `python3 script/gen_comparator.py`, which
copies each statement mechanically; do not edit them by hand. When a library statement
changes, rerun the generator (never change the library to fit the challenge). The generator

* takes its targets from the lists `PART1` and `PART2` (label, challenge name, source file
  relative to `LeanStatProve/`, library name); the namespace of a target is read off its
  source file, so targets may live in any namespace (`LeanStatProve`, `LeanStatProve.Hier`,
  `LeanStatProve.VerifierSystem`, ...);
* imports the modules of `DEF_MODULES` into the challenge and refuses to run if one of them,
  or a library module it imports directly or indirectly, is not in a `Setting` directory;
* proves each solution theorem by `exact T ..`, by `apply T <;> assumption`, or by `exact T`
  with every binder of the statement passed by name (needed when the implicit arguments
  cannot be inferred from the conclusion, as for the sample-count theorems);
* prints the two tables below with `python3 script/gen_comparator.py --table`.

A theorem whose statement uses a definition that lives in a theorem module cannot be
challenged (the challenge would not build); such targets go to the list `SKIPPED` of the
generator with the reason. At present the list is empty: every target is covered.

## How to run

```sh
# once: tools in ../comparator-tools/ (see the top-level README)
python3 script/gen_comparator.py   # regenerate Challenge.lean, Solution.lean, config.json
./script/comparator.sh             # builds Challenge and Solution, exports, runs the checker
```

On RIKYU, in a build session (see `AGENTS.md`):

```sh
./script/rikyu.sh build Challenge Solution
./script/rikyu.sh exec 'COMPARATOR_TOOLS="$LSP_BASE/comparator-tools" ./script/comparator.sh'
```

The expected last line of the output is `Your solution is okay!`.

## Latest result

2026-11-21, working tree on top of commit `2c88c74` (with the representation modules; FoML
is a git dependency since `9f159bd`): **74 theorems** (28 of Part I: 18 of the paper and 10
beyond it; 46 of Part II, including the two chaining theorems, whose proofs use the FoML
library, and the five theorems on learners on a representation),
`Lean default kernel accepts the solution` / `Your solution is okay!`. Run on a
RIKYU compute node (Linux aarch64, Lean v4.35.0, Mathlib v4.35.0, lean4export v4.35.0,
comparator `865edc1`) with Comparator's `fake-landrun` shim, i.e. without the `landrun`
sandbox (not installed on the node).

**Part II is unpublished.** `home_page/comparator.html` (the public certificate page) was
deliberately **not** updated: it still records the previous result, which covers Part I only
(2026-11-19, commit `5072ae6`, 28 theorems, same tools). Update that page when Part II is
published.

## Mapping: paper label → challenge theorem → library theorem

### Part I: the statistical-prover paper (`LeanStatProve`)

| Paper | `LeanStatProve.Challenge.` | Library theorem | Module |
|---|---|---|---|
| prop:det-mdp | `prop_det_mdp` | `LeanStatProve.VerifierSystem.det_mdp` | `LeanStatProve/MDP/DetMDP.lean` |
| prop:faithful | `prop_faithful` | `LeanStatProve.FaithfulEncoding.vstar_eq` | `LeanStatProve/MDP/Faithful.lean` |
| prop:faithful (consequence) | `prop_faithful_sp` | `LeanStatProve.FaithfulEncoding.spstar_map` | `LeanStatProve/MDP/Faithful.lean` |
| eq:avg-proof-length | `eq_avg_proof_length` | `LeanStatProve.VerifierSystem.len_eq_sum` | `LeanStatProve/MDP/Length.lean` |
| shortest-proof interpretation | `prop_shortest_proof` | `LeanStatProve.VerifierSystem.spstar_eq_measure_lstar` | `LeanStatProve/MDP/Length.lean` |
| thm:main | `thm_main` | `LeanStatProve.VerifierSystem.main_theorem` | `LeanStatProve/Main.lean` |
| cor:conditional | `cor_conditional` | `LeanStatProve.VerifierSystem.conditional_bound` | `LeanStatProve/Main.lean` |
| prop:app-wellposed | `prop_app_wellposed` | `LeanStatProve.VerifierSystem.wellposed` | `LeanStatProve/MDP/WellPosed.lean` |
| prop:app-wellposed (greedy) | `prop_app_wellposed_greedy` | `LeanStatProve.exists_greedy` | `LeanStatProve/MDP/WellPosed.lean` |
| prop:app-bellman | `prop_app_bellman` | `LeanStatProve.VerifierSystem.bellman` | `LeanStatProve/MDP/Bellman.lean` |
| V* = sup over policies | `thm_vstar_sup` | `LeanStatProve.VerifierSystem.vstar_eq_iSup_vpi` | `LeanStatProve/MDP/Bellman.lean` |
| lem:app-onestep | `lem_app_onestep` | `LeanStatProve.IsGreedyAt.regret_le` | `LeanStatProve/Regret/OneStep.lean` |
| thm:app-occupancy | `thm_app_occupancy` | `LeanStatProve.VerifierSystem.occupancy_bound` | `LeanStatProve/Regret/Occupancy.lean` |
| exact recovery (not in the paper) | `thm_exact` | `LeanStatProve.VerifierSystem.exact_recovery` | `LeanStatProve/Regret/Occupancy.lean` |
| lem:app-coverage | `lem_app_coverage` | `LeanStatProve.coverage` | `LeanStatProve/Regression/Coverage.lean` |
| thm:app-regression | `thm_app_regression` | `LeanStatProve.uniform_regression` | `LeanStatProve/Regression/Uniform.lean` |
| thm:app-margin | `thm_app_margin` | `LeanStatProve.VerifierSystem.margin_bound` | `LeanStatProve/Regret/Margin.lean` |
| prop:overflow | `prop_overflow` | `LeanStatProve.VerifierSystem.overflow_bound` | `LeanStatProve/Truncation.lean` |
| thm:value-bound (not in the paper) | `thm_value_bound` | `LeanStatProve.VerifierSystem.value_bound` | `LeanStatProve/Regret/General.lean` |
| thm:value-bound-margin (not in the paper) | `thm_value_bound_margin` | `LeanStatProve.VerifierSystem.value_bound_margin` | `LeanStatProve/Regret/General.lean` |
| thm:occupancy-eta (not in the paper) | `thm_occupancy_eta` | `LeanStatProve.VerifierSystem.occupancy_bound_approx_retention` | `LeanStatProve/Regret/General.lean` |
| prop:lipschitz-binary (not in the paper) | `prop_lipschitz_binary` | `LeanStatProve.lipschitzOnWith_binary_iff` | `LeanStatProve/Deterministic.lean` |
| lem:label-binary (not in the paper) | `lem_label_binary` | `LeanStatProve.IsLabelKernel.ae_eq_of_binary` | `LeanStatProve/Deterministic.lean` |
| thm:regression-noiseless (not in the paper) | `thm_regression_noiseless` | `LeanStatProve.uniform_regression_noiseless` | `LeanStatProve/Deterministic.lean` |
| prop:margin-automatic (not in the paper) | `prop_margin_automatic` | `LeanStatProve.VerifierSystem.marginCondition_qstar` | `LeanStatProve/Deterministic.lean` |
| thm:main-exact (not in the paper) | `thm_main_exact` | `LeanStatProve.VerifierSystem.main_theorem_exact` | `LeanStatProve/Deterministic.lean` |
| thm:rollout-occupancy (not in the paper) | `thm_rollout_occupancy` | `LeanStatProve.VerifierSystem.policy_improvement_bound` | `LeanStatProve/Rollout.lean` |
| thm:main-rollout (not in the paper) | `thm_main_rollout` | `LeanStatProve.VerifierSystem.main_theorem_rollout` | `LeanStatProve/Rollout.lean` |

Statements are in their Lean form: see `SUMMARY.md` for the differences from the printed
manuscript. Not included: the informal remarks of the paper (budget allocation, scaling-law
heuristics, the representation-learning objective of Appendix C), which are not theorems.

### Part II: the hierarchical-prover paper (`LeanStatProve.Hier`, unpublished)

The first column is the label of the manuscript where the result has one, and a short
description otherwise. The challenge names are the blueprint labels of the library theorems
with `:` and `-` replaced by `_` (e.g. `thm:topk-nomargin` gives `thm_topk_nomargin`).

| Paper | `LeanStatProve.Challenge.` | Library theorem | Module |
|---|---|---|---|
| lem:kl-topk | `lem_kl_topk` | `LeanStatProve.Hier.topk_omission_margin` | `LeanStatProve/Hier/TopK.lean` |
| top-k bound without margin | `thm_topk_nomargin` | `LeanStatProve.Hier.topk_omission_sqrt` | `LeanStatProve/Hier/TopK.lean` |
| top-k bound, sharp exponent | `thm_topk_margin_sharp` | `LeanStatProve.Hier.topk_omission_margin_sharp` | `LeanStatProve/Hier/TopK.lean` |
| top-k bound from the log-loss | `thm_topk_logloss` | `LeanStatProve.Hier.topk_omission_logloss` | `LeanStatProve/Hier/TopK.lean` |
| Pinsker | `lem_pinsker_fin` | `LeanStatProve.pinsker_fin` | `LeanStatProve/ToMathlib/Pinsker.lean` |
| thm:flat-neurips | `thm_flat_neurips` | `LeanStatProve.Hier.flat_success` | `LeanStatProve/Hier/Success.lean` |
| thm:hier-neurips | `thm_hier_neurips` | `LeanStatProve.Hier.hier_success` | `LeanStatProve/Hier/Success.lean` |
| flat guarantee, log-loss | `thm_flat_logloss` | `LeanStatProve.Hier.flat_success_logloss` | `LeanStatProve/Hier/Success.lean` |
| hierarchical guarantee with the graph priced | `thm_hier_logloss` | `LeanStatProve.Hier.hier_success_logloss` | `LeanStatProve/Hier/Success.lean` |
| ass:search-complete (proved) | `thm_search_complete` | `LeanStatProve.VerifierSystem.reachIn_of_run` | `LeanStatProve/Hier/SearchComplete.lean` |
| search fails only on an omission | `thm_search_fail_omitted` | `LeanStatProve.VerifierSystem.not_reachIn_subset_omitted` | `LeanStatProve/Hier/SearchComplete.lean` |
| search cost | `thm_search_cost` | `LeanStatProve.VerifierSystem.card_searchPaths_le` | `LeanStatProve/Hier/SearchComplete.lean` |
| thm:sample-neurips (flat) | `thm_sample_flat` | `LeanStatProve.Hier.flat_sufficient_samples` | `LeanStatProve/Hier/SampleCount.lean` |
| thm:sample-neurips (hier) | `thm_sample_hier` | `LeanStatProve.Hier.hier_sufficient_samples` | `LeanStatProve/Hier/SampleCount.lean` |
| graph-priced threshold | `thm_sample_hier_graph` | `LeanStatProve.Hier.hier_sufficient_samples_graph` | `LeanStatProve/Hier/SampleCount.lean` |
| thm:sample-neurips (ratio) | `thm_sample_neurips` | `LeanStatProve.Hier.threshold_ratio` | `LeanStatProve/Hier/SampleCount.lean` |
| thm:flat-geom-neurips (finite class) | `thm_flat_geom_neurips` | `LeanStatProve.Hier.erm_excess_risk_le_finite` | `LeanStatProve/Hier/Learning.lean` |
| geometric rate from a net | `thm_flat_geom_cover` | `LeanStatProve.Hier.erm_excess_risk_le_lipschitz` | `LeanStatProve/Hier/LearningCover.lean` |
| chaining: uniform deviation | `thm_uniform_deviation_chaining` | `LeanStatProve.Hier.uniform_deviation_chaining` | `LeanStatProve/Hier/LearningChaining.lean` |
| chaining: ERM rate N^(-1/d) | `thm_erm_chaining` | `LeanStatProve.Hier.erm_excess_risk_le_chaining` | `LeanStatProve/Hier/LearningChaining.lean` |
| lem:posterior-mismatch-neurips | `lem_posterior_mismatch_neurips` | `LeanStatProve.Hier.posterior_mismatch_fin` | `LeanStatProve/Hier/Learning.lean` |
| lem:graph-posterior-mismatch | `lem_graph_posterior_mismatch` | `LeanStatProve.Hier.graph_posterior_mismatch` | `LeanStatProve/Hier/Learning.lean` |
| prop:doob-conditional-sampling | `prop_doob_conditional_sampling` | `LeanStatProve.Hier.doob_pathProb_eq` | `LeanStatProve/Hier/Doob.lean` |
| Doob chain = conditional law | `thm_doob_conditional_law` | `LeanStatProve.Hier.doob_conditional_law` | `LeanStatProve/Hier/Doob.lean` |
| lem:unfolding-soundness | `lem_unfolding_soundness` | `LeanStatProve.Hier.unfolding_sound` | `LeanStatProve/Hier/Unfold.lean` |
| ex:two-m | `ex_two_m` | `LeanStatProve.Hier.cutCert_counts` | `LeanStatProve/Hier/Unfold.lean` |
| memoization never lengthens proofs | `thm_memo_inclusion` | `LeanStatProve.Hier.memo_reach_of_flat_reach` | `LeanStatProve/Hier/BudgetSeparation.lean` |
| memoization is conservative | `thm_memo_conservative` | `LeanStatProve.Hier.flat_provable_of_memo_reach` | `LeanStatProve/Hier/BudgetSeparation.lean` |
| shortest flat proof of the cut family | `thm_cut_flat_lstar` | `LeanStatProve.Hier.cut_flat_lstar` | `LeanStatProve/Hier/BudgetSeparation.lean` |
| budget separation | `thm_budget_separation` | `LeanStatProve.Hier.budget_separation` | `LeanStatProve/Hier/BudgetSeparation.lean` |
| direct certificate (minimal model) | `thm_certificate_direct` | `LeanStatProve.Hier.certificate_direct` | `LeanStatProve/Hier/MinimalModel.lean` |
| certificate via the per-decision rate | `thm_certificate_via_rate` | `LeanStatProve.Hier.certificate_via_rate` | `LeanStatProve/Hier/MinimalModel.lean` |
| context separation, flat lower bound | `thm_context_flat_lower` | `LeanStatProve.Hier.flat_exact_lower_bound` | `LeanStatProve/Hier/ContextSeparation.lean` |
| context separation, hierarchical upper bound | `thm_context_hier_upper` | `LeanStatProve.Hier.hier_exact_upper_bound` | `LeanStatProve/Hier/ContextSeparation.lean` |
| context separation | `thm_context_separation` | `LeanStatProve.Hier.context_separation` | `LeanStatProve/Hier/ContextSeparation.lean` |
| equivariant flat learners | `thm_context_flat_equivariant` | `LeanStatProve.Hier.equivariant_lower_bound` | `LeanStatProve/Hier/EquivariantLowerBound.lean` |
| learners on a representation, lower bound | `prop_rep_lower` | `LeanStatProve.Hier.rep_equivariant_lower_bound` | `LeanStatProve/Hier/RepresentationSeparation.lean` |
| memorizing learner is equivariant | `lem_mem_learner_equivariant` | `LeanStatProve.Hier.memLearner_isEquivariant` | `LeanStatProve/Hier/RepresentationSeparation.lean` |
| hierarchy of representations (windows) | `thm_window` | `LeanStatProve.Hier.window_separation` | `LeanStatProve/Hier/RepresentationSeparation.lean` |
| sharing across positions | `cor_position_sharing` | `LeanStatProve.Hier.position_sharing_separation` | `LeanStatProve/Hier/RepresentationSeparation.lean` |
| position-wise block learner, exact success probability | `thm_pos_window_one_exact` | `LeanStatProve.Hier.posWindow_one_mem_success` | `LeanStatProve/Hier/RepresentationSeparation.lean` |
| graph-priced separation | `thm_graph_priced_separation` | `LeanStatProve.Hier.graph_priced_separation` | `LeanStatProve/Hier/GraphPrice.lean` |
| general block distributions | `thm_context_separation_general` | `LeanStatProve.Hier.context_separation_general` | `LeanStatProve/Hier/ContextGeneral.lean` |
| independent gates | `thm_tensor_lower_bound` | `LeanStatProve.Hier.tensor_success_le` | `LeanStatProve/Hier/LowerBound.lean` |
| matching order | `thm_matching_order` | `LeanStatProve.Hier.matching_order` | `LeanStatProve/Hier/LowerBound.lean` |
| simulation and budget | `thm_simulation_budget` | `LeanStatProve.Hier.cut_simulation_budget` | `LeanStatProve/Hier/LowerBound.lean` |

Statements are in their Lean form: see `SUMMARY.md` and `ToDraft.md` for the differences from
the manuscript. The theorems of `LeanStatProve/Hier/SearchComplete.lean` are in the namespace
`LeanStatProve.VerifierSystem`, and `pinsker_fin` (namespace `LeanStatProve`) is stated with
Mathlib notions only.
