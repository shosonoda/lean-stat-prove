import LeanStatProve.Setting.Truncation
import LeanStatProve.MDP.Measurability

/-!
# High-probability truncation (`prop:overflow`)
-/

open MeasureTheory Set

namespace LeanStatProve.VerifierSystem

variable {X A : Type*} (S : VerifierSystem X A)

@[blueprint "lem:overflow-pointwise"
  (statement := /-- For every initial state,
    $V_{B,\le W}^\pi(x)\le V_B^\pi(x)\le V_{B,\le W}^\pi(x)+\mathbf 1[x\in\mathsf{Overflow}]$:
    the truncated system only removes successful trajectories, and it removes none on the
    complement of the overflow event. -/)]
theorem trunc_vpi_bounds (π : ℕ → X → A) (B : ℕ) (O : Set X) (x : X) :
    (S.truncate O).Vpi π B x ≤ S.Vpi π B x ∧
      S.Vpi π B x ≤ (S.truncate O).Vpi π B x
        + (S.overflowSet π B O).indicator (fun _ => (1 : ℝ)) x := by
  classical
  have hstep_mem (y : X) (a : A) (hy : y ∈ O) :
      (S.truncate O).step y a = y := by
    simp [VerifierSystem.truncate, hy]
  have hstep_not_mem (y : X) (a : A) (hy : y ∉ O) :
      (S.truncate O).step y a = S.step y a := by
    simp [VerifierSystem.truncate, hy]
  /-- If the truncated run is currently outside `O`, no earlier step can have been
    truncated, so its trajectory agrees with the original trajectory. -/
  have h_eq_of_not_mem : ∀ s : ℕ,
      (S.truncate O).traj π B s x ∉ O →
        (S.truncate O).traj π B s x = S.traj π B s x := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      have hprev : (S.truncate O).traj π B s x ∉ O := by
        intro hmem
        apply hs
        rw [(S.truncate O).traj_succ π B s x, hstep_mem _ _ hmem]
        exact hmem
      have heq : (S.truncate O).traj π B s x = S.traj π B s x := ih hprev
      have hprev' : S.traj π B s x ∉ O := by
        rwa [← heq]
      rw [(S.truncate O).traj_succ π B s x, S.traj_succ π B s x, heq,
        hstep_not_mem _ _ hprev']
  /-- Conversely, as long as the original run avoids `O`, the two trajectories agree. -/
  have h_eq_of_no_overflow : ∀ s : ℕ,
      (∀ k ≤ s, S.traj π B k x ∉ O) →
        (S.truncate O).traj π B s x = S.traj π B s x := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro h
      have hprev : ∀ k ≤ s, S.traj π B k x ∉ O := by
        intro k hk
        exact h k (hk.trans (Nat.le_succ s))
      have heq : (S.truncate O).traj π B s x = S.traj π B s x := ih hprev
      have hnot : S.traj π B s x ∉ O := h s (Nat.le_succ s)
      rw [(S.truncate O).traj_succ π B s x, S.traj_succ π B s x, heq,
        hstep_not_mem _ _ hnot]
  constructor
  · /-- A successful truncated run is also successful in the original system. -/
    rcases (S.truncate O).vpi_eq_zero_or_one π B x with h | h
    · rw [h]
      exact S.vpi_nonneg π B x
    · obtain ⟨s, hs, hmem⟩ := (S.truncate O).vpi_eq_one_iff_exists.1 h
      have hmem' : (S.truncate O).traj π B s x ∈ S.solved \ O := hmem
      have hnot : (S.truncate O).traj π B s x ∉ O := hmem'.2
      have heq := h_eq_of_not_mem s hnot
      have hsolved : S.traj π B s x ∈ S.solved := by
        rw [← heq]
        exact hmem'.1
      have hS : S.Vpi π B x = 1 :=
        S.vpi_eq_one_iff_exists.2 ⟨s, hs, hsolved⟩
      exact le_of_eq (h.trans hS.symm)
  · /-- On the overflow event the indicator pays for the possible loss; away from it,
    every successful original run remains successful after truncation. -/
    by_cases hover : x ∈ S.overflowSet π B O
    · rw [Set.indicator_of_mem hover]
      have hnonneg := (S.truncate O).vpi_nonneg π B x
      have hle := S.vpi_le_one π B x
      linarith
    · rw [Set.indicator_of_notMem hover, add_zero]
      rcases S.vpi_eq_zero_or_one π B x with h | h
      · rw [h]
        exact (S.truncate O).vpi_nonneg π B x
      · obtain ⟨s, hs, hmem⟩ := S.vpi_eq_one_iff_exists.1 h
        have hno : ∀ k ≤ s, S.traj π B k x ∉ O := by
          intro k hk hko
          apply hover
          exact ⟨k, hk.trans hs, hko⟩
        have heq := h_eq_of_no_overflow s hno
        have hmem' : (S.truncate O).traj π B s x ∈ (S.truncate O).solved := by
          change (S.truncate O).traj π B s x ∈ S.solved \ O
          rw [heq]
          exact ⟨hmem, hno s le_rfl⟩
        have hT : (S.truncate O).Vpi π B x = 1 :=
          (S.truncate O).vpi_eq_one_iff_exists.2 ⟨s, hs, hmem'⟩
        exact le_of_eq (h.trans hT.symm)

@[blueprint "prop:overflow"
  (statement := /-- \emph{High-probability truncation.} Let $V_{B,\le W}^\pi$ denote the
    success probability in the truncated system that sends overflow states to an absorbing
    failure state. If $\mathbb P^\pi_{q_0}(\mathsf{Overflow})\le\delta_W$, then
    \[
      \mathrm{SP}_{B,\le W}^\pi(q_0)\ \le\ \mathrm{SP}_B^\pi(q_0)
      \ \le\ \mathrm{SP}_{B,\le W}^\pi(q_0)+\delta_W .
    \]
    The inequality $V_B^\pi\ge V_{B,\le W}^\pi-\delta_W$ stated in the paper is the first one
    (it holds with $\delta_W=0$); the second one is the informative direction. -/)]
theorem overflow_bound [MeasurableSpace X] [MeasurableSpace A]
    (hF : Measurable fun z : X × A => S.step z.1 z.2) (hG : MeasurableSet S.solved)
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t)) (B : ℕ) (O : Set X) (hO : MeasurableSet O)
    (q₀ : Measure X) [IsProbabilityMeasure q₀] (δW : ℝ)
    (hδ : q₀.real (S.overflowSet π B O) ≤ δW) :
    (S.truncate O).SP π B q₀ ≤ S.SP π B q₀ ∧
      S.SP π B q₀ ≤ (S.truncate O).SP π B q₀ + δW := by
  classical
  /-- The verifier update and solved set of the truncated system are measurable. -/
  have hF' : Measurable fun z : X × A => (S.truncate O).step z.1 z.2 := by
    change Measurable fun z : X × A =>
      if z.1 ∈ O then z.1 else S.step z.1 z.2
    exact Measurable.ite (hO.preimage measurable_fst) measurable_fst hF
  have hG' : MeasurableSet (S.truncate O).solved := by
    simpa only [truncate] using hG.diff hO
  /-- Overflow is the countable union of the measurable events that the trajectory at step
    $s\le B$ lies in $O$. -/
  have hOverflow : MeasurableSet (S.overflowSet π B O) := by
    have hEq : S.overflowSet π B O =
        ⋃ s : {s : ℕ // s ≤ B}, (S.traj π B s.1) ⁻¹' O := by
      ext x
      simp only [overflowSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨s, hs, hmem⟩
        exact ⟨⟨s, hs⟩, hmem⟩
      · rintro ⟨⟨s, hs⟩, hmem⟩
        exact ⟨s, hs, hmem⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun s =>
      hO.preimage (S.measurable_traj hF π hπ B s.1)
  /-- Every measurable function valued in $[0,1]$ is integrable for the probability measure
    $q_0$. -/
  have int_of_bounded (f : X → ℝ) (hf : Measurable f)
      (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) : Integrable f q₀ := by
    refine Integrable.mono'
      (integrable_const (1 : ℝ) : Integrable (fun _ : X => (1 : ℝ)) q₀)
      hf.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    exact hf1 x
  have hV : Integrable (S.Vpi π B) q₀ :=
    int_of_bounded _ (S.measurable_vpi hF hG π hπ B)
      (S.vpi_nonneg π B) (S.vpi_le_one π B)
  have hVt : Integrable ((S.truncate O).Vpi π B) q₀ :=
    int_of_bounded _ ((S.truncate O).measurable_vpi hF' hG' π hπ B)
      ((S.truncate O).vpi_nonneg π B) ((S.truncate O).vpi_le_one π B)
  have hIndMeas :
      Measurable ((S.overflowSet π B O).indicator (fun _ : X => (1 : ℝ))) :=
    measurable_const.indicator hOverflow
  have hIndInt :
      Integrable ((S.overflowSet π B O).indicator (fun _ : X => (1 : ℝ))) q₀ := by
    refine int_of_bounded _ hIndMeas ?_ ?_
    · intro x
      by_cases hx : x ∈ S.overflowSet π B O <;> simp [Set.indicator, hx]
    · intro x
      by_cases hx : x ∈ S.overflowSet π B O <;> simp [Set.indicator, hx]
  /-- The integral of the overflow indicator is exactly the overflow probability. -/
  have hIndIntegral :
      (∫ x, (S.overflowSet π B O).indicator (fun _ : X => (1 : ℝ)) x ∂q₀) =
        q₀.real (S.overflowSet π B O) := by
    simpa only [Measure.real, smul_eq_mul, mul_one] using
      (integral_indicator_const (μ := q₀) (1 : ℝ) hOverflow)
  constructor
  · /-- Integrate the first pointwise inequality. -/
    change (∫ x, (S.truncate O).Vpi π B x ∂q₀) ≤ (∫ x, S.Vpi π B x ∂q₀)
    exact integral_mono_ae hVt hV
      (Filter.Eventually.of_forall fun x => (S.trunc_vpi_bounds π B O x).1)
  · /-- Integrate the second pointwise inequality, split the integral of the sum, and bound
      the overflow contribution by $\delta_W$. -/
    change (∫ x, S.Vpi π B x ∂q₀) ≤
      (∫ x, (S.truncate O).Vpi π B x ∂q₀) + δW
    calc
      (∫ x, S.Vpi π B x ∂q₀)
          ≤ (∫ x, ((S.truncate O).Vpi π B x +
              (S.overflowSet π B O).indicator (fun _ : X => (1 : ℝ)) x) ∂q₀) :=
        integral_mono_ae hV (hVt.add hIndInt)
          (Filter.Eventually.of_forall fun x => (S.trunc_vpi_bounds π B O x).2)
      _ = (∫ x, (S.truncate O).Vpi π B x ∂q₀) +
          (∫ x, (S.overflowSet π B O).indicator (fun _ : X => (1 : ℝ)) x ∂q₀) :=
        integral_add hVt hIndInt
      _ ≤ (∫ x, (S.truncate O).Vpi π B x ∂q₀) + δW :=
        add_le_add (le_refl _) (hIndIntegral.le.trans hδ)

end LeanStatProve.VerifierSystem
