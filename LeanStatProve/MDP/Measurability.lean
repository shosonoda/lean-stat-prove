import LeanStatProve.MDP.Bellman

/-!
# Measurability of trajectories, hitting times and values

Under measurability of the verifier update, of the solved set and of the policy, the
trajectory maps, the events `{T_G ≥ s}` and the value `V^π` are measurable. Measurability of
the set of provable states `{Prov_B}` (a projection) is shown when the action space is
countable; see also `LeanStatProve.MDP.WellPosed` for the compact case.
-/

open MeasureTheory Set

namespace LeanStatProve.VerifierSystem

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (S : VerifierSystem X A)

@[blueprint "lem:meas-traj"
  (statement := /-- If $F$ and the policy maps $\pi_t$ are measurable, every trajectory map
    $x\mapsto X_s(x)$ is measurable. -/)]
theorem measurable_traj (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t)) (B s : ℕ) :
    Measurable (S.traj π B s) := by
  induction s with
  | zero =>
    /-- At time zero, the trajectory map is the identity. -/
    exact measurable_id
  | succ s ih =>
    /-- The next state is obtained by composing the verifier update with the measurable
      state-action pair given by the induction hypothesis and the policy. -/
    change Measurable (fun x : X =>
      S.step (S.traj π B s x) (π (B - s) (S.traj π B s x)))
    exact hF.comp (ih.prodMk ((hπ (B - s)).comp ih))

@[blueprint "lem:meas-hit"
  (statement := /-- If $F$, $\mathsf G$ and the policy are measurable, the events
    $\{T_{\mathsf G}\ge s\}$ and $\{T_{\mathsf G}\le B\}$ are measurable. -/)]
theorem measurableSet_le_hit (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t)) (B s : ℕ) :
    MeasurableSet {x | (s : ℕ∞) ≤ S.hit π B x} ∧ MeasurableSet {x | S.hit π B x ≤ (s : ℕ∞)} := by
  /-- Measurability of the trajectory maps gives measurability of each solved event. -/
  have hmeas (k : ℕ) : MeasurableSet (S.traj π B k ⁻¹' S.solved) :=
    (S.measurable_traj hF π hπ B k) hG
  constructor
  · /-- The event $\{T_{\mathsf G}\ge s\}$ is a countable intersection of complements of
      solved events along the trajectory. -/
    have hset : {x | (s : ℕ∞) ≤ S.hit π B x} =
        ⋂ (k : ℕ) (_ : k < s), (S.traj π B k ⁻¹' S.solved)ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage]
      exact S.le_hit_iff π B s x
    rw [hset]
    exact MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => (hmeas k).compl
  · /-- The event $\{T_{\mathsf G}\le s\}$ is the countable union of the solved events at
      times at most $s$. -/
    have hset : {x | S.hit π B x ≤ (s : ℕ∞)} =
        ⋃ (k : ℕ) (_ : k ≤ s), S.traj π B k ⁻¹' S.solved := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop]
      exact S.hit_le_iff π B s x
    rw [hset]
    exact MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => hmeas k

@[blueprint "lem:meas-vpi"
  (statement := /-- If $F$, $\mathsf G$ and the policy are measurable, $V_B^\pi$ is
    measurable. -/)]
theorem measurable_vpi (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t)) (B : ℕ) :
    Measurable (S.Vpi π B) := by
  /-- The policy value is the indicator of the event that the hitting time is at most `B`. -/
  unfold Vpi
  /-- This event is measurable by `measurableSet\_le\_hit`, so its constant-one indicator is
  measurable. -/
  exact Measurable.indicator measurable_const
    (S.measurableSet_le_hit hF hG π hπ B B).2

omit [MeasurableSpace A] in
@[blueprint "lem:meas-reach-countable"
  (statement := /-- If the action space is countable and $F$ and $\mathsf G$ are measurable,
    the set $\{x:\mathrm{Prov}_t(x)\}$ of provable states is measurable. -/)]
theorem measurableSet_reach_of_countable [Countable A]
    (hF : ∀ a, Measurable fun x => S.step x a) (hG : MeasurableSet S.solved) (t : ℕ) :
    MeasurableSet {x | S.Reach t x} := by
  /-- Induct on the budget, writing the successor set as a countable union of preimages. -/
  induction t with
  | zero => exact hG
  | succ t ih =>
    /-- The successor recursion gives a union over the countably many actions. -/
    have hset : {x | S.Reach (t + 1) x} =
        S.solved ∪ ⋃ a, (fun x => S.step x a) ⁻¹' {x | S.Reach t x} := by
      ext x
      simp only [VerifierSystem.Reach, mem_ofPred_eq, mem_union, mem_iUnion, mem_preimage]
    rw [hset]
    exact hG.union (MeasurableSet.iUnion fun a => (hF a) ih)

omit [MeasurableSpace A] in
@[blueprint "lem:sp-measure"
  (statement := /-- $\mathrm{SP}_B^\pi(q_0)=q_0(T_{\mathsf G}\le B)$ and
    $\mathrm{SP}_B^*(q_0)=q_0(\mathrm{Prov}_B)$ whenever the events are measurable. -/)]
theorem sp_eq_measure (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X)
    (hT : MeasurableSet {x | S.hit π B x ≤ (B : ℕ∞)}) (hV : MeasurableSet {x | S.Reach B x}) :
    S.SP π B q₀ = q₀.real {x | S.hit π B x ≤ (B : ℕ∞)} ∧
      S.SPstar B q₀ = q₀.real {x | S.Reach B x} := by
  /-- Both `SP` and `SPstar` are integrals of `{0,1}`-valued indicators of the respective
  events, so they equal the measure of those events. -/
  constructor
  · /-- $\mathrm{SP}_B^{\pi}(q_0)=\int V_B^{\pi}\,dq_0$ and $V_B^{\pi}$ is the indicator of
    $\{T_{\mathsf G}\le B\}$. -/
    simp only [SP, Vpi]
    exact integral_indicator_one hT
  · /-- $\mathrm{SP}_B^*(q_0)=\int V_B^*\,dq_0$ and $V_B^*$ is the indicator of
    $\{\mathrm{Prov}_B\}$. -/
    simp only [SPstar, Vstar]
    exact integral_indicator_one hV

end LeanStatProve.VerifierSystem
