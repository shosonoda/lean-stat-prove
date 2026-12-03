#!/usr/bin/env python3
"""Generate comparator/Challenge.lean, comparator/Solution.lean and comparator/config.json
from the library, so that the challenge statements are copied mechanically.

For every entry of TARGETS the statement of the library theorem (binders and type, without
attributes such as `@[blueprint]` and without modifiers) is copied into a `section` that
reproduces the context of the theorem in its source file: the enclosing namespaces (as
`open` lines), the `open` and `variable` lines in scope, and the `open ... in` /
`omit ... in` / `set_option ... in` lines attached to the theorem. The name is replaced by
the challenge name. The challenge proves it by `sorry`; the solution by the library theorem.

The source file and the namespace of a target are not restricted: the file is given
relative to LeanStatProve/ and the qualified name is read off the file (Part I lives in
`LeanStatProve`, Part II in `LeanStatProve.Hier` and `LeanStatProve.VerifierSystem`).
The challenge imports the modules of DEF_MODULES only; the generator refuses to run when
one of them is not a definition module (a `Setting` directory) or imports, directly or
not, a library module that is not one. A statement that needs a definition living in a
theorem module can therefore not be challenged (the challenge does not build): move such a
target to SKIPPED with the reason.

Usage: python3 script/gen_comparator.py           (from anywhere; writes into comparator/)
       python3 script/gen_comparator.py --table   (print the Markdown tables of the README)
"""
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "script", "rikyu"))
import leandecl as ld  # noqa: E402

# Definition modules (relative to LeanStatProve): the only library modules the challenge imports.
DEF_MODULES = [
    "Setting.VerifierSystem", "Setting.Learning", "Setting.Truncation", "Setting.Extensions",
    "Hier.Setting.Decision", "Hier.Setting.GoalSystem", "Hier.Setting.Context",
    "Hier.Setting.Certificate", "Hier.Setting.Equivariant", "Hier.Setting.GraphPrice",
    "Hier.Setting.ContextGeneral", "Hier.Setting.Doob", "Hier.Setting.Representation",
]

# Entries: (paper label or description, challenge name, source file relative to LeanStatProve/,
# library name as written in the file). The qualified library name is read off the file.
# Part I: the statistical-prover paper (namespace `LeanStatProve`).
PART1 = [
    ("prop:det-mdp", "prop_det_mdp", "MDP/DetMDP.lean", "det_mdp"),
    ("prop:faithful", "prop_faithful", "MDP/Faithful.lean", "FaithfulEncoding.vstar_eq"),
    ("prop:faithful (consequence)", "prop_faithful_sp", "MDP/Faithful.lean",
     "FaithfulEncoding.spstar_map"),
    ("eq:avg-proof-length", "eq_avg_proof_length", "MDP/Length.lean", "len_eq_sum"),
    ("shortest-proof interpretation", "prop_shortest_proof", "MDP/Length.lean",
     "spstar_eq_measure_lstar"),
    ("thm:main", "thm_main", "Main.lean", "main_theorem"),
    ("cor:conditional", "cor_conditional", "Main.lean", "conditional_bound"),
    ("prop:app-wellposed", "prop_app_wellposed", "MDP/WellPosed.lean", "wellposed"),
    ("prop:app-wellposed (greedy)", "prop_app_wellposed_greedy", "MDP/WellPosed.lean",
     "exists_greedy"),
    ("prop:app-bellman", "prop_app_bellman", "MDP/Bellman.lean", "bellman"),
    ("V* = sup over policies", "thm_vstar_sup", "MDP/Bellman.lean", "vstar_eq_iSup_vpi"),
    ("lem:app-onestep", "lem_app_onestep", "Regret/OneStep.lean", "IsGreedyAt.regret_le"),
    ("thm:app-occupancy", "thm_app_occupancy", "Regret/Occupancy.lean", "occupancy_bound"),
    ("exact recovery (not in the paper)", "thm_exact", "Regret/Occupancy.lean",
     "exact_recovery"),
    ("lem:app-coverage", "lem_app_coverage", "Regression/Coverage.lean", "coverage"),
    ("thm:app-regression", "thm_app_regression", "Regression/Uniform.lean",
     "uniform_regression"),
    ("thm:app-margin", "thm_app_margin", "Regret/Margin.lean", "margin_bound"),
    ("prop:overflow", "prop_overflow", "Truncation.lean", "overflow_bound"),
    # Beyond the paper (M6).
    ("thm:value-bound (not in the paper)", "thm_value_bound", "Regret/General.lean",
     "value_bound"),
    ("thm:value-bound-margin (not in the paper)", "thm_value_bound_margin",
     "Regret/General.lean", "value_bound_margin"),
    ("thm:occupancy-eta (not in the paper)", "thm_occupancy_eta", "Regret/General.lean",
     "occupancy_bound_approx_retention"),
    ("prop:lipschitz-binary (not in the paper)", "prop_lipschitz_binary", "Deterministic.lean",
     "lipschitzOnWith_binary_iff"),
    ("lem:label-binary (not in the paper)", "lem_label_binary", "Deterministic.lean",
     "IsLabelKernel.ae_eq_of_binary"),
    ("thm:regression-noiseless (not in the paper)", "thm_regression_noiseless",
     "Deterministic.lean", "uniform_regression_noiseless"),
    ("prop:margin-automatic (not in the paper)", "prop_margin_automatic", "Deterministic.lean",
     "marginCondition_qstar"),
    ("thm:main-exact (not in the paper)", "thm_main_exact", "Deterministic.lean",
     "main_theorem_exact"),
    ("thm:rollout-occupancy (not in the paper)", "thm_rollout_occupancy", "Rollout.lean",
     "policy_improvement_bound"),
    ("thm:main-rollout (not in the paper)", "thm_main_rollout", "Rollout.lean",
     "main_theorem_rollout"),
]

# Part II: the hierarchical-prover paper (`LeanStatProve/Hier/`; unpublished). The challenge
# names are the blueprint labels of the library theorems with `:` and `-` replaced by `_`.
PART2 = [
    # Top-k omission and Pinsker.
    ("lem:kl-topk", "lem_kl_topk", "Hier/TopK.lean", "topk_omission_margin"),
    ("top-k bound without margin", "thm_topk_nomargin", "Hier/TopK.lean", "topk_omission_sqrt"),
    ("top-k bound, sharp exponent", "thm_topk_margin_sharp", "Hier/TopK.lean",
     "topk_omission_margin_sharp"),
    ("top-k bound from the log-loss", "thm_topk_logloss", "Hier/TopK.lean",
     "topk_omission_logloss"),
    ("Pinsker", "lem_pinsker_fin", "ToMathlib/Pinsker.lean", "pinsker_fin"),
    # Success guarantees.
    ("thm:flat-neurips", "thm_flat_neurips", "Hier/Success.lean", "flat_success"),
    ("thm:hier-neurips", "thm_hier_neurips", "Hier/Success.lean", "hier_success"),
    ("flat guarantee, log-loss", "thm_flat_logloss", "Hier/Success.lean", "flat_success_logloss"),
    ("hierarchical guarantee with the graph priced", "thm_hier_logloss", "Hier/Success.lean",
     "hier_success_logloss"),
    # Search completeness.
    ("ass:search-complete (proved)", "thm_search_complete", "Hier/SearchComplete.lean",
     "reachIn_of_run"),
    ("search fails only on an omission", "thm_search_fail_omitted", "Hier/SearchComplete.lean",
     "not_reachIn_subset_omitted"),
    ("search cost", "thm_search_cost", "Hier/SearchComplete.lean", "card_searchPaths_le"),
    # Sample counts.
    ("thm:sample-neurips (flat)", "thm_sample_flat", "Hier/SampleCount.lean",
     "flat_sufficient_samples"),
    ("thm:sample-neurips (hier)", "thm_sample_hier", "Hier/SampleCount.lean",
     "hier_sufficient_samples"),
    ("graph-priced threshold", "thm_sample_hier_graph", "Hier/SampleCount.lean",
     "hier_sufficient_samples_graph"),
    ("thm:sample-neurips (ratio)", "thm_sample_neurips", "Hier/SampleCount.lean",
     "threshold_ratio"),
    # Learning.
    ("thm:flat-geom-neurips (finite class)", "thm_flat_geom_neurips", "Hier/Learning.lean",
     "erm_excess_risk_le_finite"),
    ("geometric rate from a net", "thm_flat_geom_cover", "Hier/LearningCover.lean",
     "erm_excess_risk_le_lipschitz"),
    ("chaining: uniform deviation", "thm_uniform_deviation_chaining",
     "Hier/LearningChaining.lean", "uniform_deviation_chaining"),
    ("chaining: ERM rate N^(-1/d)", "thm_erm_chaining", "Hier/LearningChaining.lean",
     "erm_excess_risk_le_chaining"),
    ("lem:posterior-mismatch-neurips", "lem_posterior_mismatch_neurips", "Hier/Learning.lean",
     "posterior_mismatch_fin"),
    ("lem:graph-posterior-mismatch", "lem_graph_posterior_mismatch", "Hier/Learning.lean",
     "graph_posterior_mismatch"),
    # Doob teacher.
    ("prop:doob-conditional-sampling", "prop_doob_conditional_sampling", "Hier/Doob.lean",
     "doob_pathProb_eq"),
    ("Doob chain = conditional law", "thm_doob_conditional_law", "Hier/Doob.lean",
     "doob_conditional_law"),
    # Certificates, unfolding and the budget separation.
    ("lem:unfolding-soundness", "lem_unfolding_soundness", "Hier/Unfold.lean", "unfolding_sound"),
    ("ex:two-m", "ex_two_m", "Hier/Unfold.lean", "cutCert_counts"),
    ("memoization never lengthens proofs", "thm_memo_inclusion", "Hier/BudgetSeparation.lean",
     "memo_reach_of_flat_reach"),
    ("memoization is conservative", "thm_memo_conservative", "Hier/BudgetSeparation.lean",
     "flat_provable_of_memo_reach"),
    ("shortest flat proof of the cut family", "thm_cut_flat_lstar", "Hier/BudgetSeparation.lean",
     "cut_flat_lstar"),
    ("budget separation", "thm_budget_separation", "Hier/BudgetSeparation.lean",
     "budget_separation"),
    # Minimal model.
    ("direct certificate (minimal model)", "thm_certificate_direct", "Hier/MinimalModel.lean",
     "certificate_direct"),
    ("certificate via the per-decision rate", "thm_certificate_via_rate",
     "Hier/MinimalModel.lean", "certificate_via_rate"),
    # Context separation and its variants.
    ("context separation, flat lower bound", "thm_context_flat_lower",
     "Hier/ContextSeparation.lean", "flat_exact_lower_bound"),
    ("context separation, hierarchical upper bound", "thm_context_hier_upper",
     "Hier/ContextSeparation.lean", "hier_exact_upper_bound"),
    ("context separation", "thm_context_separation", "Hier/ContextSeparation.lean",
     "context_separation"),
    ("equivariant flat learners", "thm_context_flat_equivariant",
     "Hier/EquivariantLowerBound.lean", "equivariant_lower_bound"),
    ("learners on a representation, lower bound", "prop_rep_lower",
     "Hier/RepresentationSeparation.lean", "rep_equivariant_lower_bound"),
    ("memorizing learner is equivariant", "lem_mem_learner_equivariant",
     "Hier/RepresentationSeparation.lean", "memLearner_isEquivariant"),
    ("hierarchy of representations (windows)", "thm_window",
     "Hier/RepresentationSeparation.lean", "window_separation"),
    ("sharing across positions", "cor_position_sharing",
     "Hier/RepresentationSeparation.lean", "position_sharing_separation"),
    ("position-wise block learner, exact success probability", "thm_pos_window_one_exact",
     "Hier/RepresentationSeparation.lean", "posWindow_one_mem_success"),
    ("graph-priced separation", "thm_graph_priced_separation", "Hier/GraphPrice.lean",
     "graph_priced_separation"),
    ("general block distributions", "thm_context_separation_general", "Hier/ContextGeneral.lean",
     "context_separation_general"),
    # Lower bounds.
    ("independent gates", "thm_tensor_lower_bound", "Hier/LowerBound.lean", "tensor_success_le"),
    ("matching order", "thm_matching_order", "Hier/LowerBound.lean", "matching_order"),
    ("simulation and budget", "thm_simulation_budget", "Hier/LowerBound.lean",
     "cut_simulation_budget"),
]

PARTS = [
    ("Part I: the statistical-prover paper (`LeanStatProve`)", PART1),
    ("Part II: the hierarchical-prover paper (`LeanStatProve.Hier`)", PART2),
]
TARGETS = PART1 + PART2

# Targets that cannot be challenged, with the reason (e.g. the statement uses a definition
# that lives in a theorem module): (paper label or description, library name, reason).
SKIPPED = []

# Commands that determine how a later statement elaborates. `noncomputable section`,
# `public section` etc. count as `section`.
CTX_RE = re.compile(
    r"^(?:(?:@\[[^\]\n]*\][ \t]*)?(?:(?:noncomputable|public|private)[ \t]+)+(?=section\b))?"
    r"(namespace|section|end|open|variable|universe|omit|include)\b(.*(?:\n[ \t]+.*)*)", re.M)


def context(src, pos):
    """The enclosing namespaces at pos (outermost first, qualified), and the `open` / `variable` /
    `universe` / `omit` / `include` lines in scope there (those ending with `in` belong to one
    declaration: see `prefix_lines`)."""
    kind = ld.scan(src)
    stack = [{"ns": "", "lines": []}]
    for m in CTX_RE.finditer(src, 0, pos):
        if kind[m.start()] != ld.CODE:
            continue
        word, rest = m.group(1), m.group(2)
        if word == "namespace":
            stack.append({"ns": rest.strip(), "lines": []})
        elif word == "section":
            stack.append({"ns": "", "lines": []})
        elif word == "end":
            if len(stack) > 1:
                stack.pop()
        elif not re.search(r"(?<![\w'])in$", rest.rstrip()):
            stack[-1]["lines"].append(m.group(0).rstrip())
    ns, opens, lines = "", [], []
    for fr in stack:
        if fr["ns"]:
            ns = (ns + "." if ns else "") + fr["ns"]
            opens.append(ns)
        lines += fr["lines"]
    return opens, lines


def prefix_lines(src, d):
    """The `omit ... in` / `set_option ... in` / `open ... in` (etc.) lines attached to the
    declaration (before its attributes; a docstring may stand in between)."""
    out = [ln.rstrip() for ln in ld.code_only(src[d.trivia:d.start]).split("\n") if ln.strip()]
    for ln in out:
        if not re.match(r"^(omit|include|set_option|open|variable|attribute)\b.*(?<![\w'])in$", ln):
            sys.exit("unsupported line before `%s`: %s" % (d.name, ln))
    return out


def binder_names(stmt):
    """Names bound by the `(..)`, `{..}` and `⦃..⦄` binders of `theorem NAME binders : type :=`
    (instance binders and `_` are left out)."""
    kind = ld.scan(stmt)
    i, names = re.match(r"theorem\s+\S+", stmt).end(), []
    while True:
        while i < len(stmt) and (stmt[i].isspace() or kind[i] != ld.CODE):
            i += 1
        if i >= len(stmt) or stmt[i] not in "({[⦃":
            return names
        depth, head, j = 0, [], i
        while True:  # the group stmt[i..j]; head = its text before the first `:` at depth 1
            c = stmt[j] if kind[j] == ld.CODE else " "
            if c in ld.OPENERS:
                depth += 1
            elif c in ld.CLOSERS:
                depth -= 1
                if depth == 0:
                    head = None  # no `:`: not a typed binder
                    break
            elif depth == 1 and c == ":":
                break
            elif depth == 1:
                head.append(c)
            j += 1
        if head is not None and stmt[i] != "[":
            names += [t for t in "".join(head).split() if t != "_"]
        depth = 1 if head is not None else 0
        while depth:  # skip the rest of the group
            j += 1
            if kind[j] == ld.CODE:
                depth += (stmt[j] in ld.OPENERS) - (stmt[j] in ld.CLOSERS)
        i = j + 1


def wrap(items, width=100, indent="        "):
    """Join items by spaces into lines of at most `width` characters."""
    out = [items[0]]
    for it in items[1:]:
        if len(out[-1]) + 1 + len(it) <= width:
            out[-1] += " " + it
        else:
            out.append(indent + it)
    return out


IMPORT_RE = re.compile(r"^(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?(\S+)", re.M)


def module_path(mod):
    return os.path.join(ROOT, *mod.split(".")) + ".lean"


def check_def_modules():
    """The challenge imports definition modules only, also transitively: every library module
    in the import closure of DEF_MODULES lies in a `Setting` directory. Returns the closure."""
    todo, seen = ["LeanStatProve." + m for m in DEF_MODULES], []
    while todo:
        mod = todo.pop(0)
        if mod in seen:
            continue
        if "Setting" not in mod.split(".")[1:-1]:
            sys.exit("the challenge would import `%s`, which is not a definition module" % mod)
        seen.append(mod)
        src = open(module_path(mod), encoding="utf-8").read()
        todo += [m for m in IMPORT_RE.findall(ld.code_only(src))
                 if m == "LeanStatProve" or m.startswith("LeanStatProve.")]
    return seen


def entry(label, cname, rel, lname):
    """(challenge text, solution text, qualified library name) of one target."""
    path = os.path.join(ROOT, "LeanStatProve", rel)
    src = open(path, encoding="utf-8").read()
    d = ld.find(src, lname)
    qual = ld.qualified_name(src, d)
    if re.search(r"(?<![\w'])private(?![\w'])", ld.code_only(src[d.start:d.kw])):
        sys.exit("`%s` is private: it cannot be used by the solution" % qual)
    stmt = src[d.kw:d.stmt_end]  # `theorem NAME binders : type :=`
    m = re.match(r"(theorem|lemma)\s+\S+", stmt)
    stmt = "theorem " + cname + stmt[m.end():]
    opens, lines = context(src, d.start)
    pre = prefix_lines(src, d)
    head = ["section", ""]
    head += ["open " + " ".join(opens)] if opens else []
    head += lines + [""]
    doc = "/-- **%s** (`%s`). -/" % (label, qual)
    body = "\n".join(head + pre + [doc])
    chal = body + "\n" + stmt + " by\n  sorry\n\nend\n"
    # Up to three ways to apply the library theorem; the last one passes every binder of the
    # statement by name (needed when `apply` cannot infer the implicit arguments).
    alts = ["    | exact %s .." % qual, "    | (apply %s <;> assumption)" % qual]
    names = binder_names(stmt)
    if names:
        alts += wrap(["    | exact " + qual] + ["(%s := %s)" % (n, n) for n in names] + [".."])
    sol = body + "\n" + stmt + " by\n  first\n" + "\n".join(alts) + "\n\nend\n"
    return chal, sol, qual


def table(targets):
    """Markdown table of the README: label, challenge name, library theorem, module."""
    rows = ["| Paper | `LeanStatProve.Challenge.` | Library theorem | Module |", "|---|---|---|---|"]
    for label, cname, rel, lname in targets:
        rows.append("| %s | `%s` | `%s` | `LeanStatProve/%s` |"
                    % (label, cname, entry(label, cname, rel, lname)[2], rel))
    return "\n".join(rows)


def main():
    cnames = [t[1] for t in TARGETS]
    dup = sorted(set(c for c in cnames if cnames.count(c) > 1))
    if dup:
        sys.exit("duplicate challenge names: " + ", ".join(dup))
    check_def_modules()
    if sys.argv[1:] == ["--table"]:
        for title, targets in PARTS:
            print("### %s\n\n%s\n" % (title, table(targets)))
        return
    if sys.argv[1:]:
        sys.exit(__doc__)
    chal, sol, names = [], [], []
    for title, targets in PARTS:
        chal.append("/-! ## %s -/\n" % title)
        sol.append("/-! ## %s -/\n" % title)
        for label, cname, rel, lname in targets:
            c, s, _ = entry(label, cname, rel, lname)
            chal.append(c)
            sol.append(s)
            names.append("LeanStatProve.Challenge." + cname)
    top = ("/-\nComparator %s. GENERATED by script/gen_comparator.py from the library: do not edit.\n"
           "%s\n-/\n%s\n\nnamespace LeanStatProve.Challenge\n\n")
    cimp = "\n".join("import LeanStatProve." + m for m in DEF_MODULES)
    ctext = ("Every theorem states one result of the papers, in its Lean form, with the proof "
             "replaced by `sorry`.\nOnly the definition modules `LeanStatProve.Setting.*` (Part I) "
             "and `LeanStatProve.Hier.Setting.*`\n(Part II) are imported, so the trusted "
             "vocabulary of the certificate consists of the definitions\nalone.")
    stext = ("The statements of `comparator/Challenge.lean`, verbatim, each proved by the "
             "corresponding\ntheorem of the library `LeanStatProve`.")
    out = os.path.join(ROOT, "comparator")
    with open(os.path.join(out, "Challenge.lean"), "w", encoding="utf-8") as f:
        f.write(top % ("challenge", ctext, cimp) + "\n".join(chal)
                + "\nend LeanStatProve.Challenge\n")
    with open(os.path.join(out, "Solution.lean"), "w", encoding="utf-8") as f:
        opts = ("set_option linter.unusedTactic false\nset_option linter.unreachableTactic false\n"
                "set_option linter.unnecessarySeqFocus false\n\n")
        f.write(top % ("solution", stext, "import LeanStatProve") + opts + "\n".join(sol)
                + "\nend LeanStatProve.Challenge\n")
    with open(os.path.join(out, "config.json"), "w", encoding="utf-8") as f:
        json.dump({"challenge_module": "Challenge", "solution_module": "Solution",
                   "theorem_names": names,
                   "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]},
                  f, indent=2)
        f.write("\n")
    print("wrote %d challenge theorems (%s)"
          % (len(names), ", ".join("%d in part %d" % (len(t), k + 1)
                                   for k, (_, t) in enumerate(PARTS))))
    for label, lname, reason in SKIPPED:
        print("skipped: %s (`%s`): %s" % (label, lname, reason))


if __name__ == "__main__":
    main()
