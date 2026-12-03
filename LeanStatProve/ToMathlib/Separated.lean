import Mathlib
import Architect

/-!
# Separated finite sets and measures with a lower bound on the mass of balls

General-purpose lemmas on a pseudo-metric space `Z` with a probability measure `μ`.

* `card_mul_le_one_of_separated`: if the points of a finite set `T` are pairwise at distance
  at least `2 * ρ` and every ball `B(x, ρ)`, `x ∈ T`, has mass at least `p`, then
  `|T| * p ≤ 1` (volume / packing argument).
* `exists_finset_net_of_card_le`: if the cardinality of the `ε`-separated finite subsets of a
  set `C` is bounded, then `C` has a finite `ε`-net (a maximal `ε`-separated subset).
* `exists_finset_net_of_measure_ball_ge`: if every ball `B(z, ρ)`, `z ∈ C`, has mass at
  least `p > 0`, then `C` has a `2 * ρ`-net `T ⊆ C` with `|T| * p ≤ 1`.

Compactness (or total boundedness) of `C` is not assumed: the mass bound gives it.
The module depends on Mathlib only.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LeanStatProve

variable {Z : Type*} [PseudoMetricSpace Z]

@[blueprint "lem:card-mul-le-one-of-separated"
  (statement := /-- \emph{Packing bound.} Let $\mu$ be a probability measure on a
    pseudo-metric space, $T$ a finite set whose distinct points are at distance at least
    $2\rho$, and assume $\mu(B(x,\rho))\ge p$ for every $x\in T$. Then $|T|\,p\le 1$. -/)]
theorem card_mul_le_one_of_separated [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (T : Finset Z) {ρ p : ℝ}
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 * ρ ≤ dist x y)
    (hp : ∀ x ∈ T, ENNReal.ofReal p ≤ μ (Metric.ball x ρ)) :
    (T.card : ℝ) * p ≤ 1 := by
  /-- Step 1: if $p\le 0$ there is nothing to prove. -/
  rcases le_or_gt p 0 with hp0 | hp0
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hp0).trans zero_le_one
  /-- Step 2: the balls $B(x,\rho)$, $x\in T$, are pairwise disjoint and measurable. -/
  have hdisj : (T : Set Z).PairwiseDisjoint fun x => Metric.ball x ρ := by
    intro x hx y hy hxy
    exact Metric.ball_disjoint_ball (by linarith [hsep x hx y hy hxy])
  have hmeas : ∀ x ∈ T, MeasurableSet (Metric.ball x ρ) := fun x _ =>
    Metric.isOpen_ball.measurableSet
  /-- Step 3: hence $|T|\,p\le\sum_{x\in T}\mu(B(x,\rho))=\mu(\bigcup_{x\in T}B(x,\rho))
  \le 1$. -/
  have hsum : (T.card : ℝ≥0∞) * ENNReal.ofReal p ≤ 1 :=
    calc (T.card : ℝ≥0∞) * ENNReal.ofReal p
        = ∑ _x ∈ T, ENNReal.ofReal p := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, μ (Metric.ball x ρ) := Finset.sum_le_sum hp
      _ = μ (⋃ x ∈ T, Metric.ball x ρ) := (measure_biUnion_finset hdisj hmeas).symm
      _ ≤ 1 := prob_le_one
  /-- Step 4: transfer the inequality from $[0,\infty]$ to $\mathbb R$. -/
  have h1 : ENNReal.ofReal ((T.card : ℝ) * p) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    exact hsum
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h1

@[blueprint "lem:exists-finset-net-of-card-le"
  (statement := /-- \emph{Maximal separated sets are nets.} Let $\mathcal C$ be a subset of a
    pseudo-metric space and $\varepsilon>0$. Assume that every finite set
    $T\subseteq\mathcal C$ whose distinct points are at distance at least $\varepsilon$ has at
    most $B$ points. Then there is such a set $T$ which is an $\varepsilon$-net of
    $\mathcal C$: every $z\in\mathcal C$ is at distance less than $\varepsilon$ from a point
    of $T$. -/)]
theorem exists_finset_net_of_card_le (C : Set Z) {ε : ℝ} (hε : 0 < ε) (B : ℕ)
    (hB : ∀ T : Finset Z, (T : Set Z) ⊆ C → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ε ≤ dist x y) →
      T.card ≤ B) :
    ∃ T : Finset Z, (T : Set Z) ⊆ C ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ε ≤ dist x y) ∧
      ∀ z ∈ C, ∃ x ∈ T, dist z x < ε := by
  classical
  /-- Step 1: let $n$ be the largest cardinality of an $\varepsilon$-separated finite subset
  of $\mathcal C$ (it exists because the cardinalities are bounded by $B$ and the empty set is
  separated), and let $T$ be a separated set with $n$ points. -/
  let P : ℕ → Prop := fun n => ∃ T : Finset Z, (T : Set Z) ⊆ C ∧
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ε ≤ dist x y) ∧ T.card = n
  have hP0 : P 0 := ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨T, hTC, hTsep, hTcard⟩ : P (Nat.findGreatest P B) :=
    Nat.findGreatest_spec (Nat.zero_le B) hP0
  refine ⟨T, hTC, hTsep, fun z hz => ?_⟩
  /-- Step 2: if some $z\in\mathcal C$ were at distance at least $\varepsilon$ from every
  point of $T$, then $T\cup\{z\}$ would be a separated set with $n+1$ points, contradicting
  the maximality of $n$. -/
  by_contra hcon
  have hfar : ∀ x ∈ T, ε ≤ dist z x := fun x hx => not_lt.1 fun hlt => hcon ⟨x, hx, hlt⟩
  have hzT : z ∉ T := fun hzT => by
    have := hfar z hzT
    rw [dist_self] at this
    exact absurd hε (not_lt.2 this)
  have hsep' : ∀ x ∈ insert z T, ∀ y ∈ insert z T, x ≠ y → ε ≤ dist x y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with hxz | hxT
    · rcases Finset.mem_insert.1 hy with hyz | hyT
      · exact absurd (hxz.trans hyz.symm) hxy
      · rw [hxz]
        exact hfar y hyT
    · rcases Finset.mem_insert.1 hy with hyz | hyT
      · rw [hyz, dist_comm]
        exact hfar x hxT
      · exact hTsep x hxT y hyT hxy
  have hsub' : ((insert z T : Finset Z) : Set Z) ⊆ C := by
    intro x hx
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with hxz | hxT
    · rw [hxz]
      exact hz
    · exact hTC (Finset.mem_coe.2 hxT)
  have hcard' : (insert z T).card = Nat.findGreatest P B + 1 := by
    rw [Finset.card_insert_of_notMem hzT, hTcard]
  have hle : Nat.findGreatest P B + 1 ≤ Nat.findGreatest P B :=
    Nat.le_findGreatest (hcard' ▸ hB _ hsub' hsep') ⟨insert z T, hsub', hsep', hcard'⟩
  exact absurd hle (Nat.not_succ_le_self _)

@[blueprint "lem:exists-finset-net-of-measure-ball-ge"
  (statement := /-- \emph{Nets from a mass lower bound.} Let $\mu$ be a probability measure
    on a pseudo-metric space, $\mathcal C$ a set, $\rho>0$ and $p>0$ with
    $\mu(B(z,\rho))\ge p$ for every $z\in\mathcal C$. Then there is a finite set
    $T\subseteq\mathcal C$ with $|T|\,p\le 1$ such that every $z\in\mathcal C$ is at distance
    less than $2\rho$ from a point of $T$. No compactness of $\mathcal C$ is needed. -/)]
theorem exists_finset_net_of_measure_ball_ge [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (C : Set Z) {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p)
    (hmass : ∀ z ∈ C, ENNReal.ofReal p ≤ μ (Metric.ball z ρ)) :
    ∃ T : Finset Z, (T : Set Z) ⊆ C ∧ (T.card : ℝ) * p ≤ 1 ∧
      ∀ z ∈ C, ∃ x ∈ T, dist z x < 2 * ρ := by
  /-- Step 1: by the packing bound, every $2\rho$-separated finite subset $T$ of $\mathcal C$
  satisfies $|T|\,p\le 1$, hence $|T|\le\lceil 1/p\rceil$. -/
  have hpack : ∀ T : Finset Z, (T : Set Z) ⊆ C →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 * ρ ≤ dist x y) → (T.card : ℝ) * p ≤ 1 :=
    fun T hTC hTsep => card_mul_le_one_of_separated μ T hTsep
      fun x hx => hmass x (hTC (Finset.mem_coe.2 hx))
  have hB : ∀ T : Finset Z, (T : Set Z) ⊆ C →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 * ρ ≤ dist x y) → T.card ≤ ⌈1 / p⌉₊ := by
    intro T hTC hTsep
    have h1 : (T.card : ℝ) ≤ 1 / p := (le_div_iff₀ hp).2 (hpack T hTC hTsep)
    exact_mod_cast h1.trans (Nat.le_ceil _)
  /-- Step 2: a maximal $2\rho$-separated subset is a $2\rho$-net, and it satisfies the
  packing bound. -/
  obtain ⟨T, hTC, hTsep, hTnet⟩ :=
    exists_finset_net_of_card_le C (by linarith : (0 : ℝ) < 2 * ρ) ⌈1 / p⌉₊ hB
  exact ⟨T, hTC, hpack T hTC hTsep, hTnet⟩

end LeanStatProve
