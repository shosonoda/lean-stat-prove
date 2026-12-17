import LeanStatProve.Hier.Setting.Inlined
import LeanStatProve.Hier.RepresentationSeparation
import LeanStatProve.Hier.ContextGeneral
import LeanStatProve.Hier.EquivariantLowerBound

/-!
# Copies are free, context is not

Necessary and sufficient numbers of training theorems for the family of
`LeanStatProve.Hier.Setting.Inlined` (proofs of depth `d` in which subgoals are reused).

* `nodeSucc_mem_iff`, `frac_copies`, `copies_threshold`: a learner that treats every step of the
  inlined proof as a separate problem needs a number of theorems that does not depend on the
  multiplicities.
* `recurrence_bound`: an equivariant learner proves a test theorem with probability at most the
  probability that the representation of the root occurs in the data, plus the probability that
  the best fixed list contains the first action (for a countable set of actions: the
  definition of an equivariant learner only compares the probabilities of single lists, which
  can all be zero if there are uncountably many actions).
* `opaque_success_le`, `opaque_threshold`, `opaque_general`: learners that see the whole goal.
* `window_success_le`, `posWindow_success_le`: learners that see the first `w` components.

The sufficient numbers are in `LeanStatProve.Hier.InlinedUpper`.
-/

open MeasureTheory

namespace LeanStatProve.Hier

section Counting

/-- The number of steps of the inlined proof. -/
@[blueprint "thm:card-node"
  (statement := /-- The inlined proof has $\sum_{i<d}\prod_{j<i}c_j$ steps. -/)]
theorem card_node (c : ℕ → ℕ) (d : ℕ) :
    Fintype.card (Node c d) = ∑ i : Fin d, ∏ j : Fin (i : ℕ), c j := by
  simp [Fintype.card_sigma, Fintype.card_pi]

/-- With every goal used twice the inlined proof has `2 ^ d - 1` steps. -/
@[blueprint "thm:card-node-two"
  (statement := /-- For $c_j=2$ the inlined proof has $2^d-1$ steps. -/)]
theorem card_node_two (d : ℕ) : Fintype.card (Node (fun _ => 2) d) = 2 ^ d - 1 := by
  rw [card_node]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) d, Nat.geomSum_eq le_rfl]
  simp

end Counting

section Copies

variable {J A R : Type*} [Fintype J] [DecidableEq J] [DecidableEq A] [DecidableEq R]

omit [Fintype J] [DecidableEq J] in
/-- If the value of the representation determines the first component of the goal, the prover of
the memorizing learner succeeds iff the value at every node occurs in the training data. -/
private theorem nodeSucc_memNode_iff {c : ℕ → ℕ} {d N : ℕ} {φ : Node c d → (Fin d → J) → R}
    (hφ : ∀ ν ν' y y', φ ν y = φ ν' y' → y ν.1 = y' ν'.1)
    (θ : J → A) (xs : Fin N → Fin d → J) (x : Fin d → J) :
    NodeSucc φ memNode θ xs x ↔ ∀ ν, ∃ k ν', φ ν' (xs k) = φ ν x := by
  have hmem : ∀ z a, (z, a) ∈ (nodeData φ θ xs).toFinset ↔
      ∃ k ν', φ ν' (xs k) = z ∧ θ (xs k ν'.1) = a := by
    intro z a
    simp [nodeData]
  refine forall_congr' fun ν => ?_
  unfold memNode memLearner
  constructor
  · -- A recorded action comes from a training theorem.
    intro h
    split_ifs at h with hcard
    · obtain ⟨k, ν', h1, -⟩ := (hmem _ _).mp (mem_recorded.mp h)
      exact ⟨k, ν', h1⟩
    · simp at h
  · -- All actions recorded at the value are the action of the test goal.
    rintro ⟨k, ν', h1⟩
    have hrec : recorded (nodeData φ θ xs).toFinset (φ ν x) = {θ (x ν.1)} := by
      ext a
      rw [mem_recorded, hmem, Finset.mem_singleton]
      constructor
      · rintro ⟨k', ν'', h2, rfl⟩
        rw [hφ _ _ _ _ h2]
      · rintro rfl
        exact ⟨k, ν', h1, by rw [hφ _ _ _ _ h1]⟩
    rw [hrec]
    simp

/-- **Copies do not cost training theorems.** -/
@[blueprint "thm:copies-iff"
  (statement := /-- Let $\psi$ be a map on goals that determines the first component, and let the
    multiplicities be positive. The memorizing learner on $(\text{node},\psi(\text{goal}))$, which
    treats every step of the inlined proof as a separate problem, proves $x$ if and only if for
    every level $i$ there is a training theorem with the same value of $\psi$ at level $i$. The
    condition does not involve the multiplicities. -/)]
theorem nodeSucc_mem_iff {c : ℕ → ℕ} (hc : ∀ j, 0 < c j) {d N : ℕ} (ψ : List J → R)
    (hψ : ∀ s t : List J, s ≠ [] → t ≠ [] → ψ s = ψ t → s.head? = t.head?)
    (θ : J → A) (xs : Fin N → Fin d → J) (x : Fin d → J) :
    NodeSucc (c := c) (fun ν y => (ν, ψ (suffix y ν.1))) memNode θ xs x ↔
      ∀ i : Fin d, ∃ k, ψ (suffix (xs k) i) = ψ (suffix x i) := by
  rw [nodeSucc_memNode_iff]
  · constructor
    · intro h i
      /-- Every level $i$ has a node because the multiplicities are positive. -/
      obtain ⟨k, ν', h'⟩ := h ⟨i, fun j => ⟨0, hc j⟩⟩
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h'
      exact ⟨k, h2⟩
    · intro h ν
      obtain ⟨k, hk⟩ := h ν.1
      exact ⟨k, ν, by rw [hk]⟩
  · /-- The value of the representation determines the head of the goal, hence the action. -/
    intro ν ν' y y' h
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h
    have h3 := hψ _ _ (suffix_ne_nil y ν.1) (suffix_ne_nil y' ν.1) h2
    rw [head?_suffix, head?_suffix] at h3
    exact Option.some.inj h3

/-- The exact success probability of the learner that learns every step separately. -/
@[blueprint "thm:copies-exact"
  (statement := /-- For uniform theorems the memorizing learner on $(\text{node},x_i)$ succeeds with
    probability exactly $\bigl(1-(1-\frac1n)^N\bigr)^d$, whatever the multiplicities. -/)]
theorem frac_copies [Nonempty J] {c : ℕ → ℕ} (hc : ∀ j, 0 < c j) (d N : ℕ) (θ : J → A) :
    frac (fun p : (Fin N → Fin d → J) × (Fin d → J) =>
        NodeSucc (c := c) (fun ν y => (ν, y ν.1)) memNode θ p.1 p.2) =
      (1 - (1 - 1 / (Fintype.card J : ℝ)) ^ N) ^ d := by
  rw [← posWindow_one_seen_frac (J := J) d N]
  congr 1
  funext p
  rw [repSeen_posWindow_one_iff, nodeSucc_memNode_iff]
  · refine propext ⟨fun h i => ?_, fun h ν => ?_⟩
    · obtain ⟨k, ν', h'⟩ := h ⟨i, fun j => ⟨0, hc j⟩⟩
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h'
      exact ⟨k, h2⟩
    · obtain ⟨k, hk⟩ := h ν.1
      exact ⟨k, ν, by rw [hk]⟩
  · intro ν ν' y y' h
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h
    exact h2

/-- `n log (d / δ)` training theorems suffice for the learner of `frac_copies`. -/
@[blueprint "thm:copies-threshold"
  (statement := /-- $N\ge n\log\frac d\delta$ training theorems suffice for success probability
    $1-\delta$ of the learner that learns every step of the inlined proof separately. -/)]
theorem copies_threshold [Nonempty J] {c : ℕ → ℕ} (hc : ∀ j, 0 < c j) {d N : ℕ} (hd : 0 < d)
    (θ : J → A) {δ : ℝ} (hδ : 0 < δ)
    (hN : (Fintype.card J : ℝ) * Real.log (d / δ) ≤ N) :
    1 - δ ≤ frac (fun p : (Fin N → Fin d → J) × (Fin d → J) =>
        NodeSucc (c := c) (fun ν y => (ν, y ν.1)) memNode θ p.1 p.2) := by
  rw [frac_copies hc d N θ]
  have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  have hn1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set u : ℝ := (1 - 1 / (Fintype.card J : ℝ)) ^ N with hu
  have h0 : 0 ≤ 1 - 1 / (Fintype.card J : ℝ) := by
    rw [sub_nonneg, div_le_one hn]
    exact hn1
  have hu1 : u ≤ 1 := pow_le_one₀ h0 (by
    have : 0 ≤ 1 / (Fintype.card J : ℝ) := by positivity
    linarith)
  /-- Step 1. $u=(1-\frac1n)^N\le e^{-N/n}\le\delta/d$. -/
  have hu2 : u ≤ δ / d := by
    calc u ≤ Real.exp (-(1 / (Fintype.card J : ℝ))) ^ N :=
          pow_le_pow_left₀ h0 (by
            have := Real.add_one_le_exp (-(1 / (Fintype.card J : ℝ)))
            linarith) N
      _ = Real.exp (-(N / (Fintype.card J : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (-Real.log (d / δ)) := by
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          rw [le_div_iff₀ hn, mul_comm]
          exact hN
      _ = δ / d := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  /-- Step 2. Bernoulli's inequality $(1-u)^d\ge1-du$. -/
  have hb := one_add_mul_le_pow (a := -u) (by linarith) d
  have h3 : (d : ℝ) * u ≤ δ := by
    calc (d : ℝ) * u ≤ d * (δ / d) := mul_le_mul_of_nonneg_left hu2 hd'.le
      _ = δ := by field_simp
  calc 1 - δ ≤ 1 + d * -u := by linarith
    _ ≤ (1 + -u) ^ d := hb
    _ = (1 - u) ^ d := by rw [← sub_eq_add_neg]

end Copies

section Link

variable {J A R Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The memorizing learner belongs to the class of the lower bounds. -/
@[blueprint "thm:mem-equivariant"
  (statement := /-- The memorizing learner is permutation-equivariant. -/)]
theorem isRandomEquivariant_memNode [DecidableEq A] [DecidableEq R] :
    IsRandomEquivariant P (fun _ : Ω => memNode (R := R) (A := A)) := by
  constructor
  · intro D z Λ
    exact MeasurableSet.const _
  · intro σ D z Λ
    /-- A permutation is injective, so the set of actions recorded at the value is unchanged. -/
    have hrec : recorded (D.map (Prod.map σ id)).toFinset (σ z) = recorded D.toFinset z := by
      ext a
      rw [mem_recorded, mem_recorded, Multiset.mem_toFinset, Multiset.mem_toFinset,
        Multiset.mem_map]
      constructor
      · rintro ⟨⟨z', a'⟩, h, h'⟩
        obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h'
        have h2 : z' = z := σ.injective h1
        rwa [h2] at h
      · intro h
        exact ⟨(z, a), h, rfl⟩
    have h : memNode (D.map (Prod.map σ id)) (σ z) = memNode D z := by
      unfold memNode memLearner
      rw [hrec]
    rw [h]

/-- For a learner without randomness and uniform theorems, `succProb` is the fraction of the pairs
(training theorems, test theorem) on which it succeeds. -/
@[blueprint "thm:succ-prob-deterministic"
  (statement := /-- For a deterministic learner and uniform theorems the success probability is the
    fraction of the pairs (training theorems, test theorem) on which the learner succeeds; the
    lower and the upper bounds of this module are about the same quantity. -/)]
theorem succProb_deterministic [Fintype J] {c : ℕ → ℕ} {d N : ℕ}
    (φ : Node c d → (Fin d → J) → R) (L : Multiset (R × A) → R → Finset A) (θ : J → A) :
    succProb P (uniformWeight (Fin d → J)) N φ (fun _ => L) θ =
      frac (fun p : (Fin N → Fin d → J) × (Fin d → J) => NodeSucc φ L θ p.1 p.2) := by
  classical
  rw [← wprob_uniformWeight, ← prodWeight_uniformWeight, wprob_prodWeight_fst]
  unfold succProb
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [piWeight_uniformWeight, wprob_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : NodeSucc φ L θ xs x <;> simp [h]

end Link

section Lower

variable {J A R Ω : Type*} [Fintype J] [DecidableEq J] [DecidableEq A] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype J] [DecidableEq J] [DecidableEq A] [IsProbabilityMeasure P] in
/-- For countably many actions the event that the list at a query contains a given action is
measurable. -/
private theorem IsRandomEquivariant.measurableSet_mem [Countable A]
    {L : Ω → Multiset (R × A) → R → Finset A} (hL : IsRandomEquivariant P L)
    (D : Multiset (R × A)) (z : R) (a : A) : MeasurableSet {ω | a ∈ L ω D z} := by
  have h : {ω | a ∈ L ω D z} = ⋃ Λ : {Λ : Finset A // a ∈ Λ}, {ω | L ω D z = Λ} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iUnion fun Λ => hL.meas D z Λ

omit [Fintype J] [DecidableEq J] [DecidableEq A] [IsProbabilityMeasure P] in
/-- For countably many actions, the probability that the list contains a given action is the same
at any two values of the representation that do not occur in the data. -/
private theorem IsRandomEquivariant.measure_mem_eq [Countable A]
    {L : Ω → Multiset (R × A) → R → Finset A} (hL : IsRandomEquivariant P L)
    {D : Multiset (R × A)} {z z' : R} (hz : ∀ p ∈ D, p.1 ≠ z) (hz' : ∀ p ∈ D, p.1 ≠ z')
    (a : A) : P {ω | a ∈ L ω D z} = P {ω | a ∈ L ω D z'} := by
  classical
  -- The transposition of `z` and `z'` does not change the data.
  have hD : D.map (Prod.map (Equiv.swap z z') id) = D := by
    conv_rhs => rw [← Multiset.map_id D]
    refine Multiset.map_congr rfl fun p hp => ?_
    exact Prod.ext (Equiv.swap_apply_of_ne_of_ne (hz p hp) (hz' p hp)) rfl
  have heq : ∀ Λ, P {ω | L ω D z = Λ} = P {ω | L ω D z' = Λ} := by
    intro Λ
    have h := hL.equivariant (Equiv.swap z z') D z Λ
    rw [hD, Equiv.swap_apply_left] at h
    exact h.symm
  -- Sum over the countably many lists that contain the action.
  have hsum : ∀ y, P {ω | a ∈ L ω D y} =
      ∑' Λ : {Λ : Finset A // a ∈ Λ}, P {ω | L ω D y = Λ} := by
    intro y
    have h : {ω | a ∈ L ω D y} = ⋃ Λ : {Λ : Finset A // a ∈ Λ}, {ω | L ω D y = Λ} := by
      ext ω
      simp
    rw [h]
    refine measure_iUnion (f := fun Λ : {Λ : Finset A // a ∈ Λ} => {ω | L ω D y = Λ}) ?_
      fun Λ => hL.meas D y Λ
    intro Λ Λ' hne
    refine Set.disjoint_left.mpr fun ω h1 h2 => hne (Subtype.ext ?_)
    have h1' : L ω D y = Λ := h1
    have h2' : L ω D y = Λ' := h2
    exact h1'.symm.trans h2'
  rw [hsum, hsum]
  exact tsum_congr fun Λ => heq Λ

/-- **Recurrence bound.** -/
@[blueprint "lem:recurrence"
  (statement := /-- Let the training theorems and the test theorem be independent with distribution
    $\mu$, let $L$ be a randomized permutation-equivariant learner on a representation $\varphi$
    whose lists have at most $B$ actions, and let $\beta$ bound the probability that a fixed list
    of at most $B$ actions contains the first action of a proof. Then the success probability is at
    most the probability that $\varphi(\varnothing,x)$ occurs in the training data plus
    $\beta$. -/)]
theorem recurrence_bound [Countable A] {c : ℕ → ℕ} {d : ℕ} (hd : 0 < d)
    {μ : (Fin d → J) → ℝ} (hμ : IsPMF μ)
    (N : ℕ) (φ : Node c d → (Fin d → J) → R) {L : Ω → Multiset (R × A) → R → Finset A}
    (hL : IsRandomEquivariant P L) {B : ℕ} (hB : ∀ ω D z, (L ω D z).card ≤ B) (θ : J → A)
    {β : ℝ} (hβ : ∀ Λ : Finset A, Λ.card ≤ B → wprob μ (fun x => θ (x ⟨0, hd⟩) ∈ Λ) ≤ β) :
    succProb P μ N φ L θ ≤
      wprob (prodWeight (piWeight μ) μ) (fun p : (Fin N → Fin d → J) × (Fin d → J) =>
        ∃ k ν, φ ν (p.1 k) = φ (Node.root c hd) p.2) + β := by
  classical
  have hβ0 : 0 ≤ β := (wprob_nonneg hμ.nonneg _).trans (hβ ∅ (by simp))
  have hsumN : ∑ xs : Fin N → Fin d → J, piWeight μ xs = 1 := by
    rw [sum_piWeight, hμ.sum_eq_one, one_pow]
  /-- Step 1. It suffices to bound the conditional success probability for fixed training
  theorems. -/
  suffices h : ∀ xs : Fin N → Fin d → J,
      ∑ x, μ x * P.real {ω | NodeSucc φ (L ω) θ xs x} ≤
        wprob μ (fun x => ∃ k ν, φ ν (xs k) = φ (Node.root c hd) x) + β by
    rw [wprob_prodWeight_fst]
    calc succProb P μ N φ L θ
        = ∑ xs : Fin N → Fin d → J, piWeight μ xs *
            ∑ x, μ x * P.real {ω | NodeSucc φ (L ω) θ xs x} := by
          unfold succProb
          refine Finset.sum_congr rfl fun xs _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
      _ ≤ ∑ xs : Fin N → Fin d → J, piWeight μ xs *
            (wprob μ (fun x => ∃ k ν, φ ν (xs k) = φ (Node.root c hd) x) + β) :=
          Finset.sum_le_sum fun xs _ =>
            mul_le_mul_of_nonneg_left (h xs) (piWeight_nonneg hμ.nonneg xs)
      _ = _ := by
          simp only [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumN, one_mul]
  intro xs
  set D := nodeData φ θ xs with hD
  have hunseen : ∀ z, (¬ ∃ k ν, φ ν (xs k) = z) → ∀ p ∈ D, p.1 ≠ z := by
    intro z hz p hp hpz
    simp only [hD, nodeData, Multiset.mem_map] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact hz ⟨q.1, q.2, hpz⟩
  have hle1 : ∀ S : Set Ω, P.real S ≤ 1 := fun S => measureReal_le_one
  by_cases hall : ∀ x, ∃ k ν, φ ν (xs k) = φ (Node.root c hd) x
  · /-- Step 2. If the root value of every theorem occurs in the data, the first term is $1$. -/
    have h1 : wprob μ (fun x => ∃ k ν, φ ν (xs k) = φ (Node.root c hd) x) = 1 := by
      rw [wprob_eq_sum, ← hμ.sum_eq_one]
      exact Finset.sum_congr rfl fun x _ => ite_eq_left (hall x)
    rw [h1]
    calc ∑ x, μ x * P.real {ω | NodeSucc φ (L ω) θ xs x} ≤ ∑ x, μ x :=
          Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hμ.nonneg x) (hle1 _)
      _ ≤ 1 + β := by rw [hμ.sum_eq_one]; linarith
  /-- Step 3. Otherwise fix a value $z_0$ that does not occur in the data. For every theorem
  whose root value does not occur, the list at its root has the distribution of the list at
  $z_0$. -/
  push Not at hall
  obtain ⟨x₀, hx₀⟩ := hall
  set z₀ := φ (Node.root c hd) x₀ with hz₀
  have hz₀' : ∀ p ∈ D, p.1 ≠ z₀ := hunseen z₀ (by push Not; exact hx₀)
  have hstep : ∀ x, P.real {ω | NodeSucc φ (L ω) θ xs x} ≤
      (if ∃ k ν, φ ν (xs k) = φ (Node.root c hd) x then 1 else 0) +
        P.real {ω | θ (x ⟨0, hd⟩) ∈ L ω D z₀} := by
    intro x
    split_ifs with hx
    · have : 0 ≤ P.real {ω | θ (x ⟨0, hd⟩) ∈ L ω D z₀} := measureReal_nonneg
      linarith [hle1 {ω | NodeSucc φ (L ω) θ xs x}]
    · rw [zero_add]
      calc P.real {ω | NodeSucc φ (L ω) θ xs x}
          ≤ P.real {ω | θ (x ⟨0, hd⟩) ∈ L ω D (φ (Node.root c hd) x)} :=
            measureReal_mono fun ω hω => hω (Node.root c hd)
        _ = P.real {ω | θ (x ⟨0, hd⟩) ∈ L ω D z₀} := by
            unfold Measure.real
            rw [hL.measure_mem_eq (hunseen _ hx) hz₀']
  /-- Step 4. At the fixed value $z_0$ the list does not depend on the test theorem; exchange
  the sum over the test theorems and the expectation over the randomness of the learner. -/
  have hfix : ∑ x, μ x * P.real {ω | θ (x ⟨0, hd⟩) ∈ L ω D z₀} ≤ β := by
    have hms : ∀ a, MeasurableSet {ω | a ∈ L ω D z₀} := fun a => hL.measurableSet_mem D z₀ a
    have hint : ∀ x : Fin d → J, Integrable (fun ω =>
        μ x * ({ω | θ (x ⟨0, hd⟩) ∈ L ω D z₀}.indicator (1 : Ω → ℝ)) ω) P := fun x =>
      ((integrable_const (1 : ℝ)).indicator (hms _)).const_mul _
    calc ∑ x, μ x * P.real {ω | θ (x ⟨0, hd⟩) ∈ L ω D z₀}
        = ∑ x, ∫ ω, μ x * ({ω | θ (x ⟨0, hd⟩) ∈ L ω D z₀}.indicator (1 : Ω → ℝ)) ω ∂P := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [integral_const_mul, integral_indicator_one (hms _)]
      _ = ∫ ω, ∑ x, μ x * ({ω | θ (x ⟨0, hd⟩) ∈ L ω D z₀}.indicator (1 : Ω → ℝ)) ω ∂P :=
          (integral_finsetSum _ fun x _ => hint x).symm
      _ ≤ ∫ _, β ∂P := by
          refine integral_mono (integrable_finsetSum _ fun x _ => hint x)
            (integrable_const β) fun ω => ?_
          refine le_trans (le_of_eq ?_) (hβ (L ω D z₀) (hB ω D z₀))
          rw [wprob_eq_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : θ (x ⟨0, hd⟩) ∈ L ω D z₀ <;> simp [h]
      _ = β := by simp
  /-- Step 5. Sum over the test theorems. -/
  calc ∑ x, μ x * P.real {ω | NodeSucc φ (L ω) θ xs x}
      ≤ ∑ x, μ x * ((if ∃ k ν, φ ν (xs k) = φ (Node.root c hd) x then 1 else 0) +
          P.real {ω | θ (x ⟨0, hd⟩) ∈ L ω D z₀}) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) (hμ.nonneg x)
    _ = wprob μ (fun x => ∃ k ν, φ ν (xs k) = φ (Node.root c hd) x) +
          ∑ x, μ x * P.real {ω | θ (x ⟨0, hd⟩) ∈ L ω D z₀} := by
        simp only [mul_add, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_add_distrib, wprob_eq_sum]
    _ ≤ _ := by linarith

/-- **Opaque learners, arbitrary distribution.** -/
@[blueprint "thm:opaque-general"
  (statement := /-- On an opaque representation the success probability is at most
    $N\sum_x\mu(x)^2+\beta$. -/)]
theorem opaque_general [Countable A] {c : ℕ → ℕ} {d : ℕ} (hd : 0 < d)
    {μ : (Fin d → J) → ℝ} (hμ : IsPMF μ)
    (N : ℕ) {φ : Node c d → (Fin d → J) → R} (hφ : IsOpaque φ)
    {L : Ω → Multiset (R × A) → R → Finset A}
    (hL : IsRandomEquivariant P L) {B : ℕ} (hB : ∀ ω D z, (L ω D z).card ≤ B) (θ : J → A)
    {β : ℝ} (hβ : ∀ Λ : Finset A, Λ.card ≤ B → wprob μ (fun x => θ (x ⟨0, hd⟩) ∈ Λ) ≤ β) :
    succProb P μ N φ L θ ≤ N * ∑ x, μ x ^ 2 + β := by
  classical
  refine (recurrence_bound hd hμ N φ hL hB θ hβ).trans (add_le_add_left ?_ β)
  have hw : ∀ p : (Fin N → Fin d → J) × (Fin d → J), 0 ≤ prodWeight (piWeight μ) μ p :=
    prodWeight_nonneg (piWeight_nonneg hμ.nonneg) hμ.nonneg
  /-- Step 1. The root value occurs in the data only if the test theorem is a training theorem:
  goals of different levels have different lengths. -/
  have h1 : ∀ p : (Fin N → Fin d → J) × (Fin d → J),
      (∃ k ν, φ ν (p.1 k) = φ (Node.root c hd) p.2) → ∃ k, p.1 k = p.2 := by
    rintro p ⟨k, ν, h⟩
    obtain ⟨g, hg⟩ := hφ
    have h2 := congrArg g h
    rw [hg, hg] at h2
    have hlen := congrArg List.length h2
    rw [suffix_length, suffix_length] at hlen
    have hν : ν.1 = (⟨0, hd⟩ : Fin d) := by
      apply Fin.ext
      have h3 := ν.1.isLt
      simp only [Node.root] at hlen
      simp only
      omega
    rw [hν] at h2
    exact ⟨k, List.ofFn_injective h2⟩
  /-- Step 2. Union bound over the training theorems. -/
  calc wprob (prodWeight (piWeight μ) μ) (fun p : (Fin N → Fin d → J) × (Fin d → J) =>
          ∃ k ν, φ ν (p.1 k) = φ (Node.root c hd) p.2)
      ≤ wprob (prodWeight (piWeight μ) μ)
          (fun p : (Fin N → Fin d → J) × (Fin d → J) => ∃ k, p.1 k = p.2) := wprob_mono hw h1
    _ ≤ ∑ k : Fin N, wprob (prodWeight (piWeight μ) μ)
          (fun p : (Fin N → Fin d → J) × (Fin d → J) => p.1 k = p.2) := wprob_exists_le hw _
    _ = ∑ _k : Fin N, ∑ x, μ x ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [wprob_prodWeight_snd]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [wprob_piWeight_eval hμ.sum_eq_one (fun y => y = x) k, wprob_eq_point, sq]
    _ = N * ∑ x, μ x ^ 2 := by simp

/-- Independent components: the collision probability is `exp (-d H₂(p))`. -/
@[blueprint "thm:opaque-product"
  (statement := /-- If the components of a theorem are independent with distribution $p$, then
    $\sum_x\mu(x)^2=e^{-d\,H_2(p)}$. -/)]
theorem sum_thmWeight_sq {p : J → ℝ} (hp : IsPMF p) (d : ℕ) :
    ∑ x : Fin d → J, thmWeight p x ^ 2 = Real.exp (-(d * renyiTwo p)) := by
  have hpos := hp.sum_sq_pos
  calc ∑ x : Fin d → J, thmWeight p x ^ 2
      = ∑ x : Fin d → J, piWeight (fun j => p j ^ 2) x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold thmWeight piWeight
        rw [Finset.prod_pow]
    _ = (∑ j, p j ^ 2) ^ d := by rw [sum_piWeight, Fintype.card_fin]
    _ = Real.exp (-(d * renyiTwo p)) := by
        unfold renyiTwo
        rw [mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hpos]

variable [Fintype A] [Nonempty J] [Nonempty A]

omit [DecidableEq J] [Nonempty J] [Nonempty A] in
/-- For uniform theorems and a balanced table a fixed list of at most `B` actions contains the
first action of a proof with probability at most `B / K`. -/
private theorem wprob_first_mem_le {d B : ℕ} (hd : 0 < d) {θ : J → A} (hθ : IsBalanced θ)
    (Λ : Finset A) (hΛ : Λ.card ≤ B) :
    wprob (uniformWeight (Fin d → J)) (fun x => θ (x ⟨0, hd⟩) ∈ Λ) ≤
      B / (Fintype.card A : ℝ) := by
  rw [wprob_uniformWeight]
  refine (frac_coord_le (⟨0, hd⟩ : Fin d) (fun j : J => θ j ∈ Λ)).trans
    ((hθ.frac_mem_le Λ).trans ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hΛ) (Nat.cast_nonneg _)

/-- **Opaque learners, uniform theorems.** -/
@[blueprint "thm:opaque-uniform"
  (statement := /-- For uniform theorems and a balanced rule table, every randomized
    permutation-equivariant learner on an opaque representation succeeds with probability at most
    $N/n^d+B/K$, whatever the multiplicities. -/)]
theorem opaque_success_le {c : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (N : ℕ)
    {φ : Node c d → (Fin d → J) → R} (hφ : IsOpaque φ)
    {L : Ω → Multiset (R × A) → R → Finset A}
    (hL : IsRandomEquivariant P L) {B : ℕ} (hB : ∀ ω D z, (L ω D z).card ≤ B) {θ : J → A}
    (hθ : IsBalanced θ) :
    succProb P (uniformWeight (Fin d → J)) N φ L θ ≤
      N / (Fintype.card J : ℝ) ^ d + B / (Fintype.card A : ℝ) := by
  have h := opaque_general hd isPMF_uniformWeight N hφ hL hB θ
    (wprob_first_mem_le hd hθ (B := B))
  rw [sum_sq_uniformWeight, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_one_div] at h
  exact h

/-- **Opaque learners need `(1 - δ - B / K) n ^ d` training theorems.** -/
@[blueprint "thm:opaque-threshold"
  (statement := /-- For success probability $1-\delta$ such a learner needs
    $N\ge(1-\delta-\frac BK)\,n^d$ training theorems. -/)]
theorem opaque_threshold {c : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (N : ℕ)
    {φ : Node c d → (Fin d → J) → R} (hφ : IsOpaque φ)
    {L : Ω → Multiset (R × A) → R → Finset A}
    (hL : IsRandomEquivariant P L) {B : ℕ} (hB : ∀ ω D z, (L ω D z).card ≤ B) {θ : J → A}
    (hθ : IsBalanced θ) {δ : ℝ}
    (hs : 1 - δ ≤ succProb P (uniformWeight (Fin d → J)) N φ L θ) :
    (1 - δ - B / (Fintype.card A : ℝ)) * (Fintype.card J : ℝ) ^ d ≤ N := by
  have h := hs.trans (opaque_success_le hd N hφ hL hB hθ)
  have hn : (0 : ℝ) < (Fintype.card J : ℝ) ^ d :=
    pow_pos (by exact_mod_cast Fintype.card_pos (α := J)) d
  rw [← le_div_iff₀ hn]
  linarith

/-- Windows: lower bound for equivariant learners on the first `w` components of the goal. -/
@[blueprint "thm:node-window-lower"
  (statement := /-- For $1\le w\le d$, every randomized permutation-equivariant learner on the first
    $w$ components of the goal succeeds with probability at most $N(d-w+1)/n^w+B/K$. -/)]
theorem window_success_le {c : ℕ → ℕ} {d w : ℕ} (hw : 0 < w) (hwd : w ≤ d) (N : ℕ)
    {L : Ω → Multiset (List J × A) → List J → Finset A}
    (hL : IsRandomEquivariant P L) {B : ℕ} (hB : ∀ ω D z, (L ω D z).card ≤ B) {θ : J → A}
    (hθ : IsBalanced θ) :
    succProb P (uniformWeight (Fin d → J)) N
        (fun (ν : Node c d) y => window w (suffix y ν.1)) L θ ≤
      N * (d - w + 1 : ℝ) / (Fintype.card J : ℝ) ^ w + B / (Fintype.card A : ℝ) := by
  have hd : 0 < d := hw.trans_le hwd
  refine (recurrence_bound hd isPMF_uniformWeight N _ hL hB θ
    (wprob_first_mem_le hd hθ)).trans (add_le_add_left ?_ _)
  rw [piWeight_uniformWeight, prodWeight_uniformWeight, wprob_uniformWeight]
  have hdw : (0 : ℝ) ≤ (d : ℝ) - w := by
    rw [sub_nonneg]
    exact_mod_cast hwd
  refine frac_le_of_forall_fst (by positivity) fun xs => ?_
  /-- For fixed training theorems: a pair (training theorem, level) agrees with the root on the
  window with probability $n^{-w}$, and only the $d-w+1$ first levels have a window with $w$
  components. -/
  refine (frac_mono (q := fun x : Fin d → J =>
    ∃ k j, window w (suffix (xs k) j) = window w (List.ofFn x)) ?_).trans
      ((frac_window_seen_le hwd xs).trans (le_of_eq ?_))
  · rintro x ⟨k, ν, h⟩
    exact ⟨k, ν.1, h⟩
  · push_cast [Nat.cast_sub hwd]
    rw [one_div, inv_pow, div_eq_mul_inv]

/-- Windows that also show the level: lower bound. -/
@[blueprint "thm:node-pos-window-lower"
  (statement := /-- If the representation also shows the level, the bound is $N/n^w+B/K$. For
    $w=1$: a learner that does not share between levels needs $N\ge(1-\delta-\frac BK)\,n$. -/)]
theorem posWindow_success_le {c : ℕ → ℕ} {d w : ℕ} (hw : 0 < w) (hwd : w ≤ d) (N : ℕ)
    {L : Ω → Multiset ((ℕ × List J) × A) → ℕ × List J → Finset A}
    (hL : IsRandomEquivariant P L) {B : ℕ} (hB : ∀ ω D z, (L ω D z).card ≤ B) {θ : J → A}
    (hθ : IsBalanced θ) :
    succProb P (uniformWeight (Fin d → J)) N
        (fun (ν : Node c d) y => posWindow w (suffix y ν.1)) L θ ≤
      N / (Fintype.card J : ℝ) ^ w + B / (Fintype.card A : ℝ) := by
  have hd : 0 < d := hw.trans_le hwd
  refine (recurrence_bound hd isPMF_uniformWeight N _ hL hB θ
    (wprob_first_mem_le hd hθ)).trans (add_le_add_left ?_ _)
  rw [piWeight_uniformWeight, prodWeight_uniformWeight, wprob_uniformWeight]
  refine frac_le_of_forall_fst (by positivity) fun xs => ?_
  /-- The representation shows the level, so only the roots of the $N$ training theorems
  count. -/
  refine (frac_mono (q := fun x : Fin d → J =>
    ∃ k j, posWindow w (suffix (xs k) j) = posWindow w (List.ofFn x)) ?_).trans
      ((frac_posWindow_seen_le hwd xs).trans (le_of_eq ?_))
  · rintro x ⟨k, ν, h⟩
    exact ⟨k, ν.1, h⟩
  · rw [one_div, inv_pow, div_eq_mul_inv]

end Lower

end LeanStatProve.Hier
