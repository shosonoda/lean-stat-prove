import Mathlib
import Architect

/-!
# Hoeffding's inequality for averages of independent `[0, 1]`-valued random variables

Mathlib has Hoeffding's lemma (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`) and
Hoeffding's inequality for sums of independent sub-Gaussian random variables
(`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`). This file combines them
into the textbook two-sided form for the average of independent `[0, 1]`-valued random
variables with a common mean:
`μ (α < |avg - c|) ≤ 2 * exp (-2 * n * α ^ 2)`.

This file is independent of the rest of the project (it imports only Mathlib).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace LeanStatProve

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype ι]

@[blueprint "lem:hoeffding-sum"
  (statement := /-- \emph{Hoeffding's inequality, one-sided.} Let $X_1,\dots,X_n$ be
    independent random variables with values in $[0,1]$ almost surely and common mean $c$.
    Then for every $\varepsilon\ge 0$,
    \[
      \mathbb P\Bigl(\sum_{j=1}^n (X_j-c)\ge\varepsilon\Bigr)\le e^{-2\varepsilon^2/n}.
    \] -/)]
theorem measureReal_sum_sub_ge_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ j, AEMeasurable (X j) μ)
    (hrange : ∀ j, ∀ᵐ ω ∂μ, X j ω ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (hmean : ∀ j, ∫ ω, X j ω ∂μ = c) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ j, (X j ω - c)} ≤ Real.exp (-2 * ε ^ 2 / Fintype.card ι) := by
  /-- Step 1 (Hoeffding's lemma): each centered variable $X_j-c$ is sub-Gaussian with
  variance proxy $((1-0)/2)^2=1/4$. -/
  have hc0 : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
    norm_num
  have hsub : ∀ j ∈ (Finset.univ : Finset ι),
      HasSubgaussianMGF (fun ω => X j ω - c) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro j _
    have h := hasSubgaussianMGF_of_mem_Icc (hmeas j) (hrange j)
    rw [hmean j] at h
    exact h
  /-- Step 2: the centered variables are independent, so their sum is sub-Gaussian with
  variance proxy $n/4$, and the Chernoff bound gives
  $\mathbb P(\sum_j(X_j-c)\ge\varepsilon)\le\exp(-\varepsilon^2/(2\cdot n/4))$. -/
  have hind : iIndepFun (fun j ω => X j ω - c) μ :=
    hindep.comp (fun _ x => x - c) (fun _ => measurable_id.sub_const c)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hε
  have hc : ((∑ _j : ι, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = Fintype.card ι / 4 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
      hc0]
    ring
  calc μ.real {ω | ε ≤ ∑ j, (X j ω - c)}
      ≤ Real.exp (-ε ^ 2 / (2 * ((∑ _j : ι, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))) := h
    _ = Real.exp (-2 * ε ^ 2 / Fintype.card ι) := by
        rw [hc, show (2 : ℝ) * ((Fintype.card ι : ℝ) / 4) = (Fintype.card ι : ℝ) / 2 by ring,
          div_div_eq_mul_div]
        congr 2
        ring

@[blueprint "lem:hoeffding-average"
  (statement := /-- \emph{Hoeffding's inequality for an average.} Let $X_1,\dots,X_n$ be
    independent random variables with values in $[0,1]$ almost surely and common mean $c$.
    Then for every $\alpha>0$,
    \[
      \mathbb P\Bigl(\Bigl|\frac1n\sum_{j=1}^n X_j-c\Bigr|>\alpha\Bigr)\le 2e^{-2n\alpha^2}.
    \] -/)]
theorem measure_abs_avg_sub_gt_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X μ) (hmeas : ∀ j, AEMeasurable (X j) μ)
    (hrange : ∀ j, ∀ᵐ ω ∂μ, X j ω ∈ Icc (0 : ℝ) 1) {c : ℝ}
    (hmean : ∀ j, ∫ ω, X j ω ∂μ = c) {α : ℝ} (hα : 0 < α) :
    μ {ω | α < |(∑ j, X j ω) / (Fintype.card ι : ℝ) - c|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * (Fintype.card ι : ℝ) * α ^ 2)) := by
  /-- Step 0: if $n=0$ the right-hand side is $2\ge 1$. -/
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · rw [h0]
    refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal]
    norm_num
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 hpos
  have hnα : 0 ≤ (Fintype.card ι : ℝ) * α := (mul_pos hn hα).le
  have hexp : -2 * ((Fintype.card ι : ℝ) * α) ^ 2 / (Fintype.card ι : ℝ)
      = -2 * (Fintype.card ι : ℝ) * α ^ 2 := by
    field_simp
  /-- Step 1 (upper tail): the one-sided inequality with $\varepsilon=n\alpha$ gives
  $\mathbb P(\sum_j(X_j-c)\ge n\alpha)\le e^{-2n\alpha^2}$. -/
  have hup := measureReal_sum_sub_ge_le hindep hmeas hrange hmean hnα
  rw [hexp] at hup
  /-- Step 2 (lower tail): the same inequality for the variables $1-X_j$, which are
  independent, $[0,1]$-valued, with mean $1-c$. -/
  have hind' : iIndepFun (fun j ω => 1 - X j ω) μ :=
    hindep.comp (fun _ x => 1 - x) (fun _ => measurable_const.sub measurable_id)
  have hmeas' : ∀ j, AEMeasurable (fun ω => 1 - X j ω) μ := fun j => (hmeas j).const_sub 1
  have hrange' : ∀ j, ∀ᵐ ω ∂μ, 1 - X j ω ∈ Icc (0 : ℝ) 1 := fun j => by
    filter_upwards [hrange j] with ω hω
    exact ⟨by linarith [hω.2], by linarith [hω.1]⟩
  have hmean' : ∀ j, ∫ ω, (1 - X j ω) ∂μ = 1 - c := fun j => by
    rw [integral_sub (integrable_const _) (Integrable.of_mem_Icc 0 1 (hmeas j) (hrange j)),
      hmean j]
    simp
  have hlow := measureReal_sum_sub_ge_le hind' hmeas' hrange' hmean' hnα
  rw [hexp] at hlow
  /-- Step 3: the event $|\frac1n\sum_jX_j-c|>\alpha$ is contained in the union of the two
  tail events; add the two bounds. -/
  have hsub : {ω | α < |(∑ j, X j ω) / (Fintype.card ι : ℝ) - c|}
      ⊆ {ω | (Fintype.card ι : ℝ) * α ≤ ∑ j, (X j ω - c)}
        ∪ {ω | (Fintype.card ι : ℝ) * α ≤ ∑ j, (1 - X j ω - (1 - c))} := by
    intro ω hω
    have h1 : ∑ j, (X j ω - c) = (∑ j, X j ω) - (Fintype.card ι : ℝ) * c := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : ∑ j, (1 - X j ω - (1 - c)) = -(∑ j, (X j ω - c)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : (∑ j, X j ω) / (Fintype.card ι : ℝ) - c
        = (∑ j, (X j ω - c)) / (Fintype.card ι : ℝ) := by
      rw [h1]
      field_simp
    simp only [mem_ofPred_eq] at hω
    rw [h3, lt_abs] at hω
    rcases hω with h | h
    · left
      rw [lt_div_iff₀ hn] at h
      change (Fintype.card ι : ℝ) * α ≤ _
      linarith
    · right
      have h' : (∑ j, (X j ω - c)) / (Fintype.card ι : ℝ) < -α := by linarith
      rw [div_lt_iff₀ hn] at h'
      change (Fintype.card ι : ℝ) * α ≤ _
      rw [h2]
      linarith
  calc μ {ω | α < |(∑ j, X j ω) / (Fintype.card ι : ℝ) - c|}
      ≤ μ ({ω | (Fintype.card ι : ℝ) * α ≤ ∑ j, (X j ω - c)}
          ∪ {ω | (Fintype.card ι : ℝ) * α ≤ ∑ j, (1 - X j ω - (1 - c))}) := measure_mono hsub
    _ ≤ μ {ω | (Fintype.card ι : ℝ) * α ≤ ∑ j, (X j ω - c)}
          + μ {ω | (Fintype.card ι : ℝ) * α ≤ ∑ j, (1 - X j ω - (1 - c))} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * (Fintype.card ι : ℝ) * α ^ 2))
          + ENNReal.ofReal (Real.exp (-2 * (Fintype.card ι : ℝ) * α ^ 2)) :=
        add_le_add
          ((ofReal_measureReal (measure_ne_top μ _)).ge.trans (ENNReal.ofReal_le_ofReal hup))
          ((ofReal_measureReal (measure_ne_top μ _)).ge.trans (ENNReal.ofReal_le_ofReal hlow))
    _ = ENNReal.ofReal (2 * Real.exp (-2 * (Fintype.card ι : ℝ) * α ^ 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

end LeanStatProve
