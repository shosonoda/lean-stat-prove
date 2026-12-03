import Mathlib
import Architect

/-!
# Hitting probabilities of i.i.d. samples

General-purpose lemmas on the product measure `Measure.pi fun _ : ι => q` (the law of an
i.i.d. sample of size `|ι|` from `q`).

* `pi_forall_notMem`: the probability that no sample point falls into `s` is `q(sᶜ) ^ |ι|`.
* `pi_forall_notMem_le_exp`: if `q s ≥ p`, this probability is at most `exp (-|ι| p)`.
* `pi_not_forall_exists_dist_lt_le`: if every ball `B(x, ρ)`, `x ∈ T` (a finite set), has
  mass at least `p`, then the probability that some of these balls contains no sample point
  is at most `|T| exp (-|ι| p)` (union bound).

The module depends on Mathlib only.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LeanStatProve

variable {Z : Type*} [MeasurableSpace Z] {ι : Type*} [Fintype ι]

@[blueprint "lem:pi-forall-not-mem"
  (statement := /-- For a $\sigma$-finite measure $q$ and a set $s$, the product measure
    $q^{\otimes n}$ of the set of samples $(\omega_1,\dots,\omega_n)$ none of whose points
    lies in $s$ is $q(s^c)^n$. -/)]
theorem pi_forall_notMem (q : Measure Z) [SigmaFinite q] (s : Set Z) :
    (Measure.pi fun _ : ι => q) {ω | ∀ i, ω i ∉ s} = q sᶜ ^ Fintype.card ι := by
  have hset : {ω : ι → Z | ∀ i, ω i ∉ s} = Set.pi univ fun _ => sᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ_pi, mem_compl_iff]
  rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ]

@[blueprint "lem:pi-forall-not-mem-le-exp"
  (statement := /-- \emph{Miss probability.} Let $q$ be a probability measure and $s$ a
    measurable set with $q(s)\ge p$. The probability that none of $n$ i.i.d.\ samples from
    $q$ falls into $s$ is at most $(1-p)^n\le e^{-np}$. -/)]
theorem pi_forall_notMem_le_exp (q : Measure Z) [IsProbabilityMeasure q] {s : Set Z}
    (hs : MeasurableSet s) {p : ℝ} (hp : ENNReal.ofReal p ≤ q s) :
    (Measure.pi fun _ : ι => q) {ω | ∀ i, ω i ∉ s}
      ≤ ENNReal.ofReal (Real.exp (-(Fintype.card ι * p))) := by
  /-- Step 1: $q(s^c)=1-q(s)\le 1-p\le e^{-p}$. -/
  have h1 : q sᶜ ≤ ENNReal.ofReal (Real.exp (-p)) := by
    rw [prob_compl_eq_one_sub hs]
    calc 1 - q s ≤ 1 - ENNReal.ofReal p := tsub_le_tsub_left hp 1
      _ ≤ ENNReal.ofReal (1 - p) := by
          rw [tsub_le_iff_right]
          calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 - p + p) := by
                rw [sub_add_cancel, ENNReal.ofReal_one]
            _ ≤ ENNReal.ofReal (1 - p) + ENNReal.ofReal p := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal (Real.exp (-p)) :=
          ENNReal.ofReal_le_ofReal (Real.one_sub_le_exp_neg p)
  /-- Step 2: by independence the miss probability is $q(s^c)^n\le (e^{-p})^n=e^{-np}$. -/
  rw [pi_forall_notMem]
  calc q sᶜ ^ Fintype.card ι
      ≤ ENNReal.ofReal (Real.exp (-p)) ^ Fintype.card ι := pow_le_pow_left' h1 _
    _ = ENNReal.ofReal (Real.exp (-(Fintype.card ι * p))) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_neg]

@[blueprint "lem:pi-not-forall-exists-dist-lt-le"
  (statement := /-- \emph{Hitting finitely many balls.} Let $q$ be a probability measure on a
    pseudo-metric space, $T$ a finite set and $\rho,p$ real numbers with
    $q(B(x,\rho))\ge p$ for every $x\in T$. The probability that some ball $B(x,\rho)$,
    $x\in T$, contains none of $n$ i.i.d.\ samples from $q$ is at most $|T|\,e^{-np}$. -/)]
theorem pi_not_forall_exists_dist_lt_le [PseudoMetricSpace Z] [OpensMeasurableSpace Z]
    (q : Measure Z) [IsProbabilityMeasure q] (T : Finset Z) {ρ p : ℝ}
    (hp : ∀ x ∈ T, ENNReal.ofReal p ≤ q (Metric.ball x ρ)) :
    (Measure.pi fun _ : ι => q) {ω | ¬ ∀ x ∈ T, ∃ i, dist x (ω i) < ρ}
      ≤ T.card * ENNReal.ofReal (Real.exp (-(Fintype.card ι * p))) := by
  /-- Step 1: the event is contained in the union over $x\in T$ of the events ``no sample
  point lies in $B(x,\rho)$''. -/
  have hsub : {ω : ι → Z | ¬ ∀ x ∈ T, ∃ i, dist x (ω i) < ρ} ⊆
      ⋃ x ∈ T, {ω : ι → Z | ∀ i, ω i ∉ Metric.ball x ρ} := by
    intro ω hω
    by_contra hcon
    refine (show ¬ ∀ x ∈ T, ∃ i, dist x (ω i) < ρ from hω) fun x hx => ?_
    by_contra h
    refine hcon (mem_iUnion₂.2 ⟨x, hx, fun i hi => h ⟨i, ?_⟩⟩)
    rw [dist_comm]
    exact Metric.mem_ball.1 hi
  /-- Step 2: union bound, and the miss probability bound for each ball. -/
  calc (Measure.pi fun _ : ι => q) {ω | ¬ ∀ x ∈ T, ∃ i, dist x (ω i) < ρ}
      ≤ (Measure.pi fun _ : ι => q) (⋃ x ∈ T, {ω : ι → Z | ∀ i, ω i ∉ Metric.ball x ρ}) :=
        measure_mono hsub
    _ ≤ ∑ x ∈ T, (Measure.pi fun _ : ι => q) {ω : ι → Z | ∀ i, ω i ∉ Metric.ball x ρ} :=
        measure_biUnion_finset_le T _
    _ ≤ ∑ _x ∈ T, ENNReal.ofReal (Real.exp (-(Fintype.card ι * p))) :=
        Finset.sum_le_sum fun x hx =>
          pi_forall_notMem_le_exp q Metric.isOpen_ball.measurableSet (hp x hx)
    _ = T.card * ENNReal.ofReal (Real.exp (-(Fintype.card ι * p))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end LeanStatProve
