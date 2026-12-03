import LeanStatProve.MDP.Bellman
import LeanStatProve.Setting.Learning

/-!
# Well-posedness of Bellman and greedy maximizers (`prop:app-wellposed`)
-/

open Set

namespace LeanStatProve

variable {X A : Type*}

namespace VerifierSystem

variable (S : VerifierSystem X A)

@[blueprint "lem:reach-closed"
  (statement := /-- If $\mathcal A$ is compact, $\mathsf G$ is closed and $F$ is continuous,
    the set $\{x:\mathrm{Prov}_t(x)\}$ is closed for every horizon $t$. -/)]
theorem isClosed_reach [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A]
    (hG : IsClosed S.solved) (hF : Continuous fun z : X × A => S.step z.1 z.2) (t : ℕ) :
    IsClosed {x | S.Reach t x} := by
  /-- Induct on the horizon, projecting the closed one-step predecessor set onto `X`. -/
  induction t with
  | zero =>
    /-- At horizon zero, the reachable set is exactly the solved set. -/
    have hset : {x | S.Reach 0 x} = S.solved := by
      ext x
      rfl
    rw [hset]
    exact hG
  | succ t ih =>
    /-- Continuity of the verifier update makes the one-step predecessor set closed. -/
    have hpre : IsClosed {z : X × A | S.Reach t (S.step z.1 z.2)} :=
      ih.preimage hF
    /-- Projection onto `X` is a closed map because `A` is compact. -/
    have himage :
        IsClosed (Prod.fst '' {z : X × A | S.Reach t (S.step z.1 z.2)}) :=
      isClosedMap_fst_of_compactSpace _ hpre
    /-- The successor reachable set is the union of the solved set and this projection. -/
    have hset : {x | S.Reach (t + 1) x} =
        S.solved ∪ Prod.fst '' {z : X × A | S.Reach t (S.step z.1 z.2)} := by
      ext x
      simp only [VerifierSystem.Reach, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
      constructor
      · rintro (hx | ⟨a, ha⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨(x, a), ha, rfl⟩
      · rintro (hx | ⟨⟨y, a⟩, ha, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨a, ha⟩
    rw [hset]
    exact hG.union himage

@[blueprint "prop:app-wellposed"
  (statement := /-- \emph{Sufficient conditions for maximizers.} Suppose $\mathcal A$ is a
    nonempty compact space, $\mathsf G\subseteq\mathcal X$ is closed and
    $F:\mathcal X\times\mathcal A\to\mathcal X$ is continuous. Then for every finite horizon
    $t$ the Bellman value $V_t^*$ is upper semicontinuous and, for every state $x$, the
    supremum $\sup_{a\in\mathcal A}Q_t^*(x,a)$ is attained. -/)]
theorem wellposed [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (hG : IsClosed S.solved) (hF : Continuous fun z : X × A => S.step z.1 z.2) (t : ℕ) :
    UpperSemicontinuous (S.Vstar t) ∧
      ∀ x, ∃ a, ∀ a', S.Qstar t (x, a') ≤ S.Qstar t (x, a) := by
  constructor
  · /-- The value is the indicator of a closed set. At a provable state its value is `1`,
      while at every other state it vanishes on the open complement of the reachable set. -/
    intro x y hy
    by_cases hx : S.Reach t x
    · have hy1 : (1 : ℝ) < y := by
        rwa [S.vstar_of_reach hx] at hy
      filter_upwards [] with z
      exact (S.vstar_le_one t z).trans_lt hy1
    · have hcomp : IsOpen ({z | S.Reach t z}ᶜ) :=
        (S.isClosed_reach hG hF t).isOpen_compl
      have hx' : x ∈ ({z | S.Reach t z}ᶜ) := hx
      have hevent : ∀ᶠ z in nhds x, z ∈ ({z | S.Reach t z}ᶜ) :=
        hcomp.mem_nhds hx'
      filter_upwards [hevent] with z hz
      have hz' : ¬ S.Reach t z := hz
      rw [S.vstar_of_not_reach hz']
      rwa [S.vstar_of_not_reach hx] at hy
  · /-- A Bellman maximizer exists because `Qstar` takes only the values `0` and `1` and
      the action space is nonempty. -/
    exact fun x => S.exists_bellman_maximizer t x

@[blueprint "lem:meas-reach-closed"
  (statement := /-- Under the assumptions of \texttt{isClosed\_reach}, the set of provable
    states is Borel measurable. -/)]
theorem measurableSet_reach_of_compact [TopologicalSpace X] [TopologicalSpace A]
    [CompactSpace A] [MeasurableSpace X] [OpensMeasurableSpace X]
    (hG : IsClosed S.solved) (hF : Continuous fun z : X × A => S.step z.1 z.2) (t : ℕ) :
    MeasurableSet {x | S.Reach t x} := by
  /-- The reachability set is closed, and closed sets are Borel measurable. -/
  exact (S.isClosed_reach hG hF t).measurableSet

end VerifierSystem

@[blueprint "prop:app-wellposed-greedy"
  (statement := /-- \emph{Existence of the greedy action.} If
    $\mathcal C\subseteq\mathcal X\times\mathcal A$ is compact, the slice
    $\mathcal A(x)=\{a:(x,a)\in\mathcal C\}$ is nonempty and $\widehat Q$ is continuous on
    $\mathcal C$, then a greedy maximizer
    $\hat\pi(x)\in\operatorname{argmax}_{a\in\mathcal A(x)}\widehat Q(x,a)$ exists. -/)]
theorem exists_greedy [TopologicalSpace X] [T1Space X] [TopologicalSpace A]
    {C : Set (X × A)} (hC : IsCompact C) {Qhat : X × A → ℝ} (hQ : ContinuousOn Qhat C)
    {x : X} (hne : (slice C x).Nonempty) :
    ∃ a, IsGreedyAt C Qhat x a := by
  obtain ⟨a₀, ha₀⟩ := hne
  change (x, a₀) ∈ C at ha₀
  /-- Intersecting $\mathcal C$ with the closed fibre $\{x\}\times\mathcal A$ gives a nonempty compact set. -/
  have hcompact : IsCompact (C ∩ ({x} ×ˢ (Set.univ : Set A))) :=
    hC.inter_right (isClosed_singleton.prod isClosed_univ)
  have hnonempty : (C ∩ ({x} ×ˢ (Set.univ : Set A))).Nonempty :=
    ⟨(x, a₀), ha₀, rfl, Set.mem_univ _⟩
  have hcont : ContinuousOn Qhat (C ∩ ({x} ×ˢ (Set.univ : Set A))) :=
    hQ.mono Set.inter_subset_left
  /-- A continuous real-valued function on this compact set attains its maximum. -/
  obtain ⟨⟨y, a⟩, hyD, hmax⟩ := hcompact.exists_isMaxOn hnonempty hcont
  have hyC : (y, a) ∈ C := hyD.1
  have hy : y = x := hyD.2.1
  subst y
  /-- The maximizer lies in the slice and dominates every other candidate action. -/
  refine ⟨a, hyC, fun a' ha' => ?_⟩
  exact hmax ⟨ha', rfl, Set.mem_univ _⟩

end LeanStatProve
