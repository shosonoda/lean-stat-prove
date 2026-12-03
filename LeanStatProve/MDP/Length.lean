import LeanStatProve.MDP.Measurability

/-!
# Average truncated proof length and shortest proofs

The tail-sum formula `eq:avg-proof-length` and the shortest-proof interpretation of
`SP_B^*`.
-/

open MeasureTheory Set

namespace LeanStatProve.VerifierSystem

variable {X A : Type*} (S : VerifierSystem X A)

@[blueprint "lem:tonat-min-sum"
  (statement := /-- For $n\in\mathbb N\cup\{\infty\}$ and $B\in\mathbb N$,
    $n\wedge B=\sum_{s=1}^B\mathbf 1[s\le n]$. -/)]
theorem toNat_min_eq_sum (n : ℕ∞) (B : ℕ) :
    ((min n (B : ℕ∞)).toNat : ℝ)
      = ∑ s ∈ Finset.Icc 1 B, if (s : ℕ∞) ≤ n then (1 : ℝ) else 0 := by
  induction B with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.cast_zero,
      min_eq_right zero_le]
    simp
  | succ B ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    induction n using ENat.recTopCoe with
    | top =>
      rw [min_eq_right le_top, min_eq_right le_top, ite_eq_left le_top, ENat.toNat_natCast,
        ENat.toNat_natCast]
      exact Nat.cast_succ B
    | coe k =>
      by_cases h : B + 1 ≤ k
      · have h1 : ((B + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast h
        have h2 : ((B : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast (by omega : B ≤ k)
        rw [min_eq_right h1, min_eq_right h2, ite_eq_left h1, ENat.toNat_natCast,
          ENat.toNat_natCast]
        exact Nat.cast_succ B
      · have h1 : (k : ℕ∞) ≤ ((B : ℕ) : ℕ∞) := by exact_mod_cast (by omega : k ≤ B)
        have h3 : (k : ℕ∞) ≤ ((B + 1 : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : k ≤ B + 1)
        have h4 : ¬ ((B + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast h
        rw [min_eq_left h3, min_eq_left h1, ite_eq_right h4, add_zero]

@[blueprint "eq:avg-proof-length"
  (statement := /-- \emph{Tail-sum formula} for the average truncated proof length:
    \[
      \mathrm{Len}_B^\pi(q_0)=\mathbb E_{q_0}^{\pi}[T_{\mathsf G}\wedge B]
      =\sum_{s=1}^B\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s).
    \] -/)]
theorem len_eq_sum [MeasurableSpace X] (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X)
    [IsFiniteMeasure q₀]
    (hT : ∀ s : ℕ, NullMeasurableSet {x | (s : ℕ∞) ≤ S.hit π B x} q₀) :
    S.Len π B q₀ = ∑ s ∈ Finset.Icc 1 B, S.unsolvedMass π B q₀ s := by
  /-- Step 1: pointwise, $T_{\mathsf G}\wedge B=\sum_{s=1}^B\mathbf 1[T_{\mathsf G}\ge s]$. -/
  have hpt : ∀ x, ((min (S.hit π B x) (B : ℕ∞)).toNat : ℝ) =
      ∑ s ∈ Finset.Icc 1 B,
        {x | (s : ℕ∞) ≤ S.hit π B x}.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    rw [toNat_min_eq_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : (s : ℕ∞) ≤ S.hit π B x
    · rw [ite_eq_left h, Set.indicator_of_mem (by exact h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (by exact h)]
  /-- Step 2: integrate the finite sum of indicators term by term. -/
  have hint : ∀ s ∈ Finset.Icc 1 B, Integrable
      ({x | (s : ℕ∞) ≤ S.hit π B x}.indicator fun _ => (1 : ℝ)) q₀ :=
    fun s _ => (integrable_const (1 : ℝ)).indicator₀ (hT s)
  unfold Len unsolvedMass
  simp_rw [hpt]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_indicator₀ (hT s), setIntegral_const, smul_eq_mul, mul_one]

@[blueprint "lem:lstar-le"
  (statement := /-- $L^*(x)\le B$ if and only if $\mathrm{Prov}_B(x)$, i.e.\ $V_B^*(x)=1$. -/)]
theorem lstar_le_iff (B : ℕ) (x : X) : S.Lstar x ≤ (B : ℕ∞) ↔ S.Reach B x := by
  constructor
  · intro h
    /-- If `Reach B x` fails, every horizon at which `x` is reachable exceeds `B`. -/
    by_contra hB
    have h1 : ((B + 1 : ℕ) : ℕ∞) ≤ S.Lstar x := by
      unfold Lstar
      refine le_iInf fun t => ?_
      refine le_iInf fun ht => ?_
      have hBt : B < t := by
        by_contra hnot
        exact hB (S.reach_mono (Nat.le_of_not_gt hnot) ht)
      exact Nat.cast_le.2 (Nat.succ_le_of_lt hBt)
    /-- The resulting lower bound $B+1\le L^*(x)$ contradicts $L^*(x)\le B$. -/
    have h2 : B + 1 ≤ B := Nat.cast_le.1 (h1.trans h)
    omega
  · intro hB
    /-- The infimum defining `Lstar` is bounded by every admissible horizon. -/
    unfold Lstar
    exact iInf₂_le B hB

@[blueprint "prop:shortest-proof"
  (statement := /-- \emph{Shortest-proof interpretation.} $\mathrm{SP}_B^*(q_0)$ is the
    $q_0$-mass of the instances whose shortest proof fits in the budget:
    $\mathrm{SP}_B^*(q_0)=q_0(L^*\le B)$. -/)]
theorem spstar_eq_measure_lstar [MeasurableSpace X] (B : ℕ) (q₀ : Measure X)
    (hV : NullMeasurableSet {x | S.Reach B x} q₀) :
    S.SPstar B q₀ = q₀.real {x | S.Lstar x ≤ (B : ℕ∞)} := by
  /-- The shortest-proof event is exactly budgeted reachability. -/
  have hset : {x | S.Lstar x ≤ (B : ℕ∞)} = {x | S.Reach B x} := by
    ext x
    exact S.lstar_le_iff B x
  /-- Integrate the indicator using null measurability, then rewrite the event. -/
  calc
    S.SPstar B q₀ = ∫ x, {x | S.Reach B x}.indicator (fun _ => (1 : ℝ)) x ∂q₀ := by
      rfl
    _ = q₀.real {x | S.Reach B x} := by
      rw [integral_indicator₀ hV]
      simp
    _ = q₀.real {x | S.Lstar x ≤ (B : ℕ∞)} := by
      rw [hset]

end LeanStatProve.VerifierSystem
