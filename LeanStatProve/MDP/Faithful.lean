import LeanStatProve.MDP.Bellman

/-!
# Faithful abstraction preserves provability (`prop:faithful`)
-/

open MeasureTheory Set

namespace LeanStatProve

variable {R X A : Type*} {SR : VerifierSystem R A} {S : VerifierSystem X A} {e : R → X}

@[blueprint "lem:faithful-reach"
  (statement := /-- Under a faithful encoding $e$,
    $\mathrm{Prov}_B(e(r))\iff\mathrm{Prov}_B(r)$ for every lower-level state $r$ and every
    budget $B$. -/)]
theorem FaithfulEncoding.reach_iff (h : FaithfulEncoding SR S e) (B : ℕ) (r : R) :
    S.Reach B (e r) ↔ SR.Reach B r := by
  /-- Induction on $B$, for all $r$ simultaneously. -/
  induction B generalizing r with
  | zero =>
    /-- \emph{Budget $0$.} $\mathrm{Prov}_0(e(r))\iff e(r)\in\mathsf G\iff
    r\in\mathsf G_{\mathcal R}\iff\mathrm{Prov}_0(r)$, since $e$ preserves and reflects
    solved states. -/
    exact (S.reach_zero (e r)).trans ((h.solved_iff r).symm.trans (SR.reach_zero r).symm)
  | succ t ih =>
    /-- \emph{Budget $t+1$.} $\mathrm{Prov}_{t+1}(e(r))$ holds iff $e(r)\in\mathsf G$ or
    $\mathrm{Prov}_t(F(e(r),a))$ for some $a$. The first alternative is equivalent to
    $r\in\mathsf G_{\mathcal R}$; for the second, $F(e(r),a)=e(F_{\mathcal R}(r,a))$ and the
    induction hypothesis at $F_{\mathcal R}(r,a)$ give
    $\mathrm{Prov}_t(F(e(r),a))\iff\mathrm{Prov}_t(F_{\mathcal R}(r,a))$. -/
    rw [S.reach_succ, SR.reach_succ, ← h.solved_iff r]
    refine or_congr Iff.rfl (exists_congr fun a => ?_)
    rw [← h.step_comm r a]
    exact ih (SR.step r a)

@[blueprint "prop:faithful"
  (statement := /-- \emph{Faithful abstraction preserves provability.} If the encoding
    $e:\mathcal R\to\mathcal X$ is faithful, then for every $r\in\mathcal R$,
    \[
      V_B^*(e(r))=\mathbf 1[\mathrm{Prov}_B(r)=1].
    \] -/)]
theorem FaithfulEncoding.vstar_eq (h : FaithfulEncoding SR S e) (B : ℕ) (r : R) :
    S.Vstar B (e r) = {r | SR.Reach B r}.indicator (fun _ => (1 : ℝ)) r := by
  /-- $V_B^*$ is the indicator of $\{\mathrm{Prov}_B\}$ on $\mathcal X$, and
  $\mathrm{Prov}_B(e(r))\iff\mathrm{Prov}_B(r)$. If $\mathrm{Prov}_B(r)$ holds, both sides
  are $1$. -/
  by_cases hr : SR.Reach B r
  · have hmem : r ∈ {r | SR.Reach B r} := hr
    rw [S.vstar_of_reach ((h.reach_iff B r).2 hr), Set.indicator_of_mem hmem]
  · /-- Otherwise both sides are $0$. -/
    have hmem : r ∉ {r | SR.Reach B r} := hr
    rw [S.vstar_of_not_reach fun hx => hr ((h.reach_iff B r).1 hx),
      Set.indicator_of_notMem hmem]

@[blueprint "prop:faithful-sp"
  (statement := /-- Consequently, if $q_0$ is the push-forward under $e$ of a problem
    distribution $p$ on $\mathcal R$, then $\mathrm{SP}_B^*(q_0)$ is exactly the mass
    $p(\mathrm{Prov}_B=1)$ of instances that are syntactically provable within budget $B$. -/)]
theorem FaithfulEncoding.spstar_map [MeasurableSpace R] [MeasurableSpace X]
    (h : FaithfulEncoding SR S e) (B : ℕ) (p : Measure R) (he : AEMeasurable e p)
    (hV : NullMeasurableSet {x | S.Reach B x} (p.map e)) :
    S.SPstar B (p.map e) = p.real {r | SR.Reach B r} := by
  /-- \emph{Step 1.} By faithfulness,
  $e^{-1}(\{x:\mathrm{Prov}_B(x)\})=\{r:\mathrm{Prov}_B(r)\}$. -/
  have hpre : e ⁻¹' {x | S.Reach B x} = {r | SR.Reach B r} := by
    ext r
    exact h.reach_iff B r
  /-- \emph{Step 2.} $V_B^*$ is the indicator of the $e_\# p$-null-measurable set
  $\{\mathrm{Prov}_B\}$, so
  $\mathrm{SP}_B^*(e_\# p)=\int V_B^*\,\mathrm d(e_\# p)=(e_\# p)(\mathrm{Prov}_B)$. -/
  have hint : S.SPstar B (p.map e) = (p.map e).real {x | S.Reach B x} := by
    change ∫ x, {x | S.Reach B x}.indicator (fun _ => (1 : ℝ)) x ∂(p.map e) = _
    rw [integral_indicator₀ hV]
    exact setIntegral_one_eq_measureReal
  /-- \emph{Step 3.} For an a.e.-measurable $e$ and a null-measurable set,
  $(e_\# p)(\mathrm{Prov}_B)=p(e^{-1}(\mathrm{Prov}_B))=p(\mathrm{Prov}_B=1)$ by Step 1. -/
  rw [hint, measureReal_def, Measure.map_apply₀ he hV, hpre, measureReal_def]

end LeanStatProve
