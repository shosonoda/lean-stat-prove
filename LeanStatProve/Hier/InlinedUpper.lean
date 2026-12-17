import LeanStatProve.Hier.Setting.Inlined
import LeanStatProve.Hier.RepresentationSeparation
import LeanStatProve.Hier.ContextGeneral

/-!
# Sufficient numbers of training theorems for proofs with reuse

Memorizing learners on the family of `LeanStatProve.Hier.Setting.Inlined`.

* `goal_threshold`: on whole goals, `n ^ d log (1 / δ)` training theorems suffice.
* `local_success_ge`, `local_threshold`, `separation_ratio`: on the active subgoal,
  `(n / d) log (d / δ)` suffice; the separation is exponential in the depth.
* `local_general`: components with an arbitrary distribution.
* `window_success_ge`, `window_threshold`, `posWindow_threshold`: on the first `w` components.

The lower bounds are in `LeanStatProve.Hier.InlinedSeparation`.
-/

open MeasureTheory

namespace LeanStatProve.Hier

section Aux

variable {J A R : Type*}

/-! ### The memorizing learner on the inlined proof -/

/-- Membership in the training data of the inlined proofs. -/
private theorem mem_nodeData [DecidableEq R] [DecidableEq A] {c : ℕ → ℕ} {d N : ℕ}
    {φ : Node c d → (Fin d → J) → R} {θ : J → A} {xs : Fin N → Fin d → J} {p : R × A} :
    p ∈ (nodeData φ θ xs).toFinset ↔ ∃ k μ, (φ μ (xs k), θ (xs k μ.1)) = p := by
  rw [Multiset.mem_toFinset]
  unfold nodeData
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨q, -, hq⟩
    exact ⟨q.1, q.2, hq⟩
  · rintro ⟨k, μ, hq⟩
    exact ⟨(k, μ), Finset.mem_univ_val _, hq⟩

/-- The memorizing learner proves a test theorem if the representation determines the active
component and the representation of every node of the test theorem occurred in training, possibly at
another node. -/
private theorem nodeSucc_memNode_of_seen [DecidableEq R] [DecidableEq A] {c : ℕ → ℕ} {d N : ℕ}
    {φ : Node c d → (Fin d → J) → R}
    (hφ : ∀ μ ν y x, φ μ y = φ ν x → y μ.1 = x ν.1) (θ : J → A) {xs : Fin N → Fin d → J}
    {x : Fin d → J} (h : ∀ ν : Node c d, ∃ k μ, φ μ (xs k) = φ ν x) :
    NodeSucc φ memNode θ xs x := by
  intro ν
  obtain ⟨k, μ, hk⟩ := h ν
  -- Step 1. Every action recorded at the value $\varphi(\nu,x)$ is $\theta(x_i)$, because the value
  -- determines the active component $x_i$; and at least one action is recorded.
  have hrec : recorded (nodeData φ θ xs).toFinset (φ ν x) = {θ (x ν.1)} := by
    ext a
    rw [mem_recorded, mem_nodeData, Finset.mem_singleton]
    constructor
    · rintro ⟨k', μ', he⟩
      have h1 : φ μ' (xs k') = φ ν x := congrArg Prod.fst he
      have h2 : θ (xs k' μ'.1) = a := congrArg Prod.snd he
      rw [← h2, hφ _ _ _ _ h1]
    · rintro rfl
      exact ⟨k, μ, Prod.ext hk (congrArg θ (hφ _ _ _ _ hk))⟩
  -- Step 2. There is exactly one recorded action, so the memorizing learner returns it.
  change θ (x ν.1) ∈ memLearner (nodeData φ θ xs).toFinset (φ ν x)
  unfold memLearner
  rw [hrec, Finset.card_singleton, ite_eq_left le_rfl]
  exact Finset.mem_singleton_self _

/-- A map on goals that determines the first component of nonempty goals determines the active
component of a node. -/
private theorem active_eq_of_head {d : ℕ} {ρ : List J → R}
    (hρ : ∀ s t : List J, ρ s = ρ t → s.head? = t.head?) {y x : Fin d → J} {j i : Fin d}
    (h : ρ (suffix y j) = ρ (suffix x i)) : y j = x i := by
  have h1 := hρ _ _ h
  rw [head?_suffix, head?_suffix] at h1
  exact Option.some.inj h1

/-- If the multiplicities are positive, every level has a node. -/
private theorem exists_node {c : ℕ → ℕ} (hc : ∀ j, 0 < c j) {d : ℕ} (i : Fin d) :
    ∃ μ : Node c d, μ.1 = i :=
  ⟨⟨i, fun j => ⟨0, hc j⟩⟩, rfl⟩

/-- The local learner: it suffices that every component of the test theorem occurred in
training. -/
private theorem nodeSucc_local_of_hierExactSucc [DecidableEq J] [DecidableEq A] {c : ℕ → ℕ}
    (hc : ∀ j, 0 < c j) {d N : ℕ} (θ : J → A) {xs : Fin N → Fin d → J} {x : Fin d → J}
    (h : HierExactSucc xs x) :
    NodeSucc (fun (ν : Node c d) y => y ν.1) memNode θ xs x := by
  refine nodeSucc_memNode_of_seen (fun _ _ _ _ h => h) θ fun ν => ?_
  obtain ⟨k, j, hk⟩ := h ν.1
  obtain ⟨μ, rfl⟩ := exists_node hc j
  exact ⟨k, μ, hk⟩

/-- Two windows at different levels agree if their components do. -/
private theorem take_suffix_eq_of_shift {d w : ℕ} {y x : Fin d → J} {j i : Fin d}
    (hj : (j : ℕ) + w ≤ d) (hi : (i : ℕ) + w ≤ d)
    (h : ∀ s : Fin w, y ⟨j + s, by omega⟩ = x ⟨i + s, by omega⟩) :
    (suffix y j).take w = (suffix x i).take w := by
  apply List.ext_getElem?
  intro s
  simp only [suffix, List.getElem?_take, List.getElem?_drop, List.getElem?_ofFn]
  by_cases hs : s < w
  · have h1 : (j : ℕ) + s < d := by omega
    have h2 : (i : ℕ) + s < d := by omega
    rw [ite_eq_left hs, ite_eq_left hs, dite_eq_left h1, dite_eq_left h2, h ⟨s, hs⟩]
  · rw [ite_eq_right hs, ite_eq_right hs]

/-! ### Counting -/

/-- Pass from the probability of failure to the probability of success. -/
private theorem one_sub_le_frac {α : Type*} [Fintype α] [Nonempty α] {p q : α → Prop} {ε : ℝ}
    (h : ∀ a, ¬ p a → q a) (hq : frac q ≤ ε) : 1 - ε ≤ frac p := by
  have h1 := (frac_mono h).trans hq
  rw [frac_not] at h1
  linarith

/-- The restriction of a uniform function to the range of an injection is uniform. -/
private theorem frac_comp_injective_le {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {e : ι → κ} (he : Function.Injective e)
    (P : (ι → α) → Prop) :
    frac (fun f : κ → α => P fun i => f (e i)) ≤ frac P := by
  classical
  -- Split the coordinates into the range of $e$ and the others.
  have h1 : frac (fun f : κ → α => P fun i => f (e i)) =
      frac (fun q : ({k // k ∈ Set.range e} → α) × ({k // ¬ k ∈ Set.range e} → α) =>
        P fun i => q.1 ⟨e i, i, rfl⟩) :=
    frac_comp_equiv (Equiv.piEquivPiSubtypeProd (fun k => k ∈ Set.range e) fun _ => α)
      (fun q : ({k // k ∈ Set.range e} → α) × ({k // ¬ k ∈ Set.range e} → α) =>
        P fun i => q.1 ⟨e i, i, rfl⟩)
  rw [h1]
  refine frac_le_of_forall_snd (frac_nonneg _) fun _ => ?_
  -- The functions on the range of $e$ are the functions on its domain.
  have h2 := frac_comp_equiv (Equiv.arrowCongr (Equiv.ofInjective e he) (Equiv.refl α)).symm P
  exact le_of_eq h2

/-- The position `t w + s` in the block `t` of length `w` is a position of the theorem. -/
private theorem block_lt {d w a : ℕ} (had : a * w ≤ d) (t : Fin a) (s : Fin w) :
    (t : ℕ) * w + s < d := by
  have h1 : ((t : ℕ) + 1) * w ≤ a * w := Nat.mul_le_mul_right w t.isLt
  have h2 := s.isLt
  rw [Nat.add_mul, one_mul] at h1
  omega

/-- A fixed word `u` of length `w` is different from all the `a` consecutive disjoint blocks of a
uniform theorem with probability at most `(1 - n ^ (-w)) ^ a`. -/
private theorem frac_blocks_ne_le [Fintype J] {d w a : ℕ} (hw : 0 < w)
    (had : a * w ≤ d) (u : Fin w → J) :
    frac (fun y : Fin d → J => ∀ t : Fin a,
        (fun s : Fin w => y ⟨t * w + s, block_lt had t s⟩) ≠ u)
      ≤ (1 - 1 / (Fintype.card J : ℝ) ^ w) ^ a := by
  classical
  let e : Fin a × Fin w → Fin d := fun q => ⟨q.1 * w + q.2, block_lt had q.1 q.2⟩
  have he : Function.Injective e := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ h
    have h' : (t : ℕ) * w + s = t' * w + s' := congrArg Fin.val h
    have h1 : (t : ℕ) = t' := by
      have e1 : ((t : ℕ) * w + s) / w = t := by
        rw [mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt s.isLt, add_zero]
      have e2 : ((t' : ℕ) * w + s') / w = t' := by
        rw [mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt s'.isLt, add_zero]
      rw [← e1, ← e2, h']
    have h2 : (s : ℕ) = s' := by
      rw [h1] at h'
      omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  -- The blocks are independent and uniform on the words of length $w$.
  calc frac (fun y : Fin d → J => ∀ t : Fin a,
        (fun s : Fin w => y ⟨t * w + s, block_lt had t s⟩) ≠ u)
      ≤ frac (fun f : Fin a × Fin w → J => ∀ t : Fin a, (fun s => f (t, s)) ≠ u) :=
        frac_comp_injective_le he fun f => ∀ t : Fin a, (fun s => f (t, s)) ≠ u
    _ = frac (fun g : Fin a → Fin w → J => ∀ t : Fin a, g t ≠ u) :=
        frac_comp_equiv (Equiv.curry (Fin a) (Fin w) J) fun g => ∀ t : Fin a, g t ≠ u
    _ = (1 - 1 / (Fintype.card J : ℝ) ^ w) ^ a := by
        have h := frac_forall_pi (ι := Fin a) (fun v : Fin w → J => v ≠ u)
        rw [frac_ne, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
        exact h

/-- If `T log (C / δ) ≤ M` then `C (1 - 1 / T) ^ M ≤ δ`. -/
private theorem mul_one_sub_pow_le_of_log {C T δ : ℝ} {M : ℕ} (hC : 0 < C) (hT : 1 ≤ T)
    (hδ : 0 < δ) (hM : T * Real.log (C / δ) ≤ M) : C * (1 - 1 / T) ^ M ≤ δ := by
  have hT0 : 0 < T := by linarith
  have hbase : 0 ≤ 1 - 1 / T := by
    have : 1 / T ≤ 1 := (div_le_one hT0).mpr hT
    linarith
  have h1 : 1 - 1 / T ≤ Real.exp (-(1 / T)) := by
    have := Real.add_one_le_exp (-(1 / T))
    linarith
  have hlog : Real.log (C / δ) ≤ M / T := by
    rw [le_div_iff₀ hT0, mul_comm]
    exact hM
  have hexp : (1 - 1 / T) ^ M ≤ δ / C :=
    calc (1 - 1 / T) ^ M ≤ Real.exp (-(1 / T)) ^ M := pow_le_pow_left₀ hbase h1 _
      _ = Real.exp (-(M / T)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (-Real.log (C / δ)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
      _ = δ / C := by rw [Real.exp_neg, Real.exp_log (div_pos hC hδ), inv_div]
  calc C * (1 - 1 / T) ^ M ≤ C * (δ / C) := mul_le_mul_of_nonneg_left hexp hC.le
    _ = δ := by field_simp

end Aux

section Upper

variable {J A : Type*} [Fintype J] [DecidableEq J] [DecidableEq A] [Nonempty J]

/-- Memorizing whole goals: `n ^ d log (1 / δ)` training theorems suffice. -/
@[blueprint "thm:goal-threshold"
  (statement := /-- The memorizing learner on goals succeeds with probability at least $1-\delta$ if
    $N\ge n^d\log\frac1\delta$. -/)]
theorem goal_threshold {c : ℕ → ℕ} {d N : ℕ} (θ : J → A) {δ : ℝ} (hδ : 0 < δ)
    (hN : (Fintype.card J : ℝ) ^ d * Real.log (1 / δ) ≤ N) :
    1 - δ ≤ frac (fun p : (Fin N → Fin d → J) × (Fin d → J) =>
        NodeSucc (fun (ν : Node c d) y => suffix y ν.1) memNode θ p.1 p.2) := by
  have hn1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hT : (1 : ℝ) ≤ (Fintype.card J : ℝ) ^ d := one_le_pow₀ hn1
  refine one_sub_le_frac (q := fun p => ∀ k, p.1 k ≠ p.2) ?_ ?_
  · /-- Step 1. The learner succeeds if the test theorem is one of the training theorems. -/
    intro p hp k hk
    refine hp (nodeSucc_memNode_of_seen (fun μ ν y x h =>
      active_eq_of_head (ρ := id) (fun s t h => congrArg List.head? h) h) θ fun ν => ?_)
    exact ⟨k, ν, by rw [hk]⟩
  · /-- Step 2. This fails with probability $(1-n^{-d})^N\le\delta$. -/
    refine frac_le_of_forall_snd hδ.le fun x => ?_
    have h := frac_forall_pi (ι := Fin N) (fun y : Fin d → J => y ≠ x)
    rw [frac_ne, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
    refine (le_of_eq h).trans ?_
    have h2 := mul_one_sub_pow_le_of_log one_pos hT hδ hN
    rwa [one_mul] at h2

/-- Memorizing the active subgoal. -/
@[blueprint "thm:local-fail"
  (statement := /-- Let $c_j\ge1$. The memorizing learner on the active subgoal $x_i$ succeeds with
    probability at least $1-d\,(1-\frac1n)^{Nd}$. -/)]
theorem local_success_ge {c : ℕ → ℕ} (hc : ∀ j, 0 < c j) {d N : ℕ} (θ : J → A) :
    1 - d * (1 - 1 / (Fintype.card J : ℝ)) ^ (N * d) ≤
      frac (fun p : (Fin N → Fin d → J) × (Fin d → J) =>
        NodeSucc (fun (ν : Node c d) y => y ν.1) memNode θ p.1 p.2) := by
  /-- The learner succeeds if every component of the test theorem occurred in training, which is the
  event of the block-local learner of the family without copies. -/
  have hub := (hier_exact_upper_bound (J := J) d N).1
  refine one_sub_le_frac (fun p hp => ?_) hub
  exact fun h => hp (nodeSucc_local_of_hierExactSucc hc θ h)

/-- **`(n / d) log (d / δ)` training theorems suffice for the local learner.** -/
@[blueprint "thm:local-threshold"
  (statement := /-- Let $c_j\ge1$. The memorizing learner on the active subgoal succeeds with
    probability at least $1-\delta$ if $N\ge\frac nd\log\frac d\delta$. -/)]
theorem local_threshold {c : ℕ → ℕ} (hc : ∀ j, 0 < c j) {d N : ℕ} (hd : 0 < d)
    (θ : J → A) {δ : ℝ} (hδ : 0 < δ)
    (hN : (Fintype.card J : ℝ) / d * Real.log (d / δ) ≤ N) :
    1 - δ ≤ frac (fun p : (Fin N → Fin d → J) × (Fin d → J) =>
        NodeSucc (fun (ν : Node c d) y => y ν.1) memNode θ p.1 p.2) := by
  have hn1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  /-- The failure probability is at most $d(1-\frac1n)^{Nd}\le d\,e^{-Nd/n}\le\delta$. -/
  have hM : (Fintype.card J : ℝ) * Real.log (d / δ) ≤ ((N * d : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    calc (Fintype.card J : ℝ) * Real.log (d / δ)
        = (Fintype.card J : ℝ) / d * Real.log (d / δ) * d := by field_simp
      _ ≤ N * d := mul_le_mul_of_nonneg_right hN hd'.le
  have h1 := mul_one_sub_pow_le_of_log hd' hn1 hδ hM
  have h2 := local_success_ge (J := J) hc (d := d) (N := N) θ
  linarith

/-- The ratio of the necessary number of `opaque_threshold` and the sufficient number of
`local_threshold`. -/
@[blueprint "thm:separation-ratio"
  (statement := /-- The ratio of the necessary number of the opaque learners and the sufficient
    number of the local one is
    $\frac{(1-\delta-B/K)\,d\,n^{d-1}}{\log(d/\delta)}$. -/)]
theorem separation_ratio {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {δ κ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    ((1 - δ - κ) * (n : ℝ) ^ d) / ((n : ℝ) / d * Real.log (d / δ)) =
      (1 - δ - κ) * d * (n : ℝ) ^ (d - 1) / Real.log (d / δ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hpow : (n : ℝ) ^ d = (n : ℝ) ^ (d - 1) * n := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hpow]
  rcases eq_or_ne (Real.log (d / δ)) 0 with h0 | h0
  · rw [h0, mul_zero, div_zero, div_zero]
  · field_simp

/-- The local learner for independent components with an arbitrary distribution. -/
@[blueprint "thm:local-general"
  (statement := /-- Let $c_j\ge1$. If the components are independent with distribution $p$, the
    local memorizing learner fails with probability at most $d\sum_jp_j(1-p_j)^{Nd}$, and
    this is at most $n/N$. -/)]
theorem local_general {c : ℕ → ℕ} (hc : ∀ j, 0 < c j) {d N : ℕ} {p : J → ℝ}
    (hp : IsPMF p) (θ : J → A) :
    1 - d * ∑ j, p j * (1 - p j) ^ (N * d) ≤
      wprob (prodWeight (piWeight (thmWeight p)) (thmWeight p))
        (fun q : (Fin N → Fin d → J) × (Fin d → J) =>
          NodeSucc (fun (ν : Node c d) y => y ν.1) memNode θ q.1 q.2) ∧
    (0 < N → d * ∑ j, p j * (1 - p j) ^ (N * d) ≤ (Fintype.card J : ℝ) / N) := by
  have hT : IsPMF (thmWeight p : (Fin d → J) → ℝ) := isPMF_thmWeight hp
  have hS : IsPMF (piWeight (thmWeight p) : (Fin N → Fin d → J) → ℝ) := isPMF_sampleWeight hp
  have hV0 : ∀ b : (Fin N → Fin d → J) × (Fin d → J),
      0 ≤ prodWeight (piWeight (thmWeight p)) (thmWeight p) b :=
    prodWeight_nonneg hS.nonneg hT.nonneg
  have hV1 : ∑ b : (Fin N → Fin d → J) × (Fin d → J),
      prodWeight (piWeight (thmWeight p)) (thmWeight p) b = 1 := by
    rw [sum_prodWeight, hS.sum_eq_one, hT.sum_eq_one, one_mul]
  have hub := hier_exact_upper_bound_general hp d N
  refine ⟨?_, fun hN => hub.2.1.trans (hub.2.2 hN)⟩
  /-- The learner fails only if some component of the test theorem did not occur in training, which
  is bounded by the theorem on the family without copies. -/
  have h1 : wprob (prodWeight (piWeight (thmWeight p)) (thmWeight p))
      (fun q : (Fin N → Fin d → J) × (Fin d → J) =>
        ¬ NodeSucc (fun (ν : Node c d) y => y ν.1) memNode θ q.1 q.2)
      ≤ d * ∑ j, p j * (1 - p j) ^ (N * d) :=
    (wprob_mono hV0 fun q hq h => hq (nodeSucc_local_of_hierExactSucc hc θ h)).trans hub.1
  rw [wprob_not, hV1] at h1
  linarith

/-- Windows: the memorizing learner. A training theorem contains `d / w` disjoint windows. -/
@[blueprint "thm:node-window-upper"
  (statement := /-- For $1\le w\le d$ and $c_j\ge1$ the memorizing learner on the first $w$
    components fails with probability at most
    $(d-w+1)(1-n^{-w})^{N\lfloor d/w\rfloor}+(w-1)(1-n^{-(w-1)})^N$. -/)]
theorem window_success_ge {c : ℕ → ℕ} (hc : ∀ j, 0 < c j) {d w N : ℕ} (hw : 0 < w)
    (hwd : w ≤ d) (θ : J → A) :
    1 - ((d - w + 1 : ℝ) * (1 - 1 / (Fintype.card J : ℝ) ^ w) ^ (N * (d / w)) +
        (w - 1 : ℝ) * (1 - 1 / (Fintype.card J : ℝ) ^ (w - 1)) ^ N) ≤
      frac (fun p : (Fin N → Fin d → J) × (Fin d → J) =>
        NodeSucc (fun (ν : Node c d) y => window w (suffix y ν.1)) memNode θ p.1 p.2) := by
  have hn1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hbase : ∀ l : ℕ, (0 : ℝ) ≤ 1 - 1 / (Fintype.card J : ℝ) ^ l := fun l => by
    have h := one_le_pow₀ hn1 (n := l)
    have := (div_le_one (zero_lt_one.trans_le h)).mpr h
    linarith
  have had : d / w * w ≤ d := Nat.div_mul_le_self d w
  /-- Step 1. The event of failure at the level $i$: for $i\le d-w$ none of the disjoint windows at
  the levels $0,w,2w,\dots$ of the training theorems is the window of the test theorem; for $i>d-w$
  no training theorem has the same goal at the level $i$. -/
  let Q : Fin d → (Fin N → Fin d → J) × (Fin d → J) → Prop := fun i p =>
    if h : (i : ℕ) + w ≤ d then
      ∀ k, ∀ t : Fin (d / w), (fun s : Fin w => p.1 k ⟨t * w + s, block_lt had t s⟩) ≠
        fun s : Fin w => p.2 ⟨i + s, (Nat.add_lt_add_left s.isLt _).trans_le h⟩
    else ∀ k, (suffix (p.1 k) i).take (w - 1) ≠ (suffix p.2 i).take (w - 1)
  refine one_sub_le_frac (q := fun p => ∃ i, Q i p) ?_ ?_
  · /-- Step 2. If there is no failure at any level, every window of the test theorem occurred in
    training. -/
    intro p hp
    by_contra hQ
    push Not at hQ
    refine hp (nodeSucc_memNode_of_seen (fun μ ν y x h =>
      active_eq_of_head (ρ := window w) (window_head hw) h) θ fun ν => ?_)
    have hi := hQ ν.1
    by_cases h : (ν.1 : ℕ) + w ≤ d
    · simp only [Q, dite_eq_left h] at hi
      push Not at hi
      obtain ⟨k, t, hkt⟩ := hi
      have hj : (t : ℕ) * w < d := block_lt had t ⟨0, hw⟩
      have hjw : (t : ℕ) * w + w ≤ d := by
        have h1 : ((t : ℕ) + 1) * w ≤ d / w * w := Nat.mul_le_mul_right w t.isLt
        rw [Nat.add_mul, one_mul] at h1
        omega
      obtain ⟨μ, hμ⟩ := exists_node hc (⟨t * w, hj⟩ : Fin d)
      refine ⟨k, μ, ?_⟩
      change (suffix (p.1 k) μ.1).take w = (suffix p.2 ν.1).take w
      rw [hμ]
      exact take_suffix_eq_of_shift hjw h fun s => congrFun hkt s
    · simp only [Q, dite_eq_right h] at hi
      push Not at hi
      obtain ⟨k, hk⟩ := hi
      refine ⟨k, ν, ?_⟩
      have hfull : ∀ y : Fin d → J, ∀ l, w - 1 ≤ l → (suffix y ν.1).take l = suffix y ν.1 := by
        intro y l hl
        refine List.take_of_length_le ?_
        rw [suffix_length]
        omega
      rw [hfull _ _ le_rfl, hfull _ _ le_rfl] at hk
      change (suffix (p.1 k) ν.1).take w = (suffix p.2 ν.1).take w
      rw [hk]
  · /-- Step 3. The probability of failure at one level. -/
    have hQ : ∀ i : Fin d, frac (Q i) ≤ if (i : ℕ) + w ≤ d then
        (1 - 1 / (Fintype.card J : ℝ) ^ w) ^ (N * (d / w))
        else (1 - 1 / (Fintype.card J : ℝ) ^ (w - 1)) ^ N := by
      intro i
      by_cases h : (i : ℕ) + w ≤ d
      · rw [ite_eq_left h]
        refine frac_le_of_forall_snd (pow_nonneg (hbase w) _) fun x => ?_
        simp only [Q, dite_eq_left h]
        have h1 := frac_forall_pi (ι := Fin N) (fun y : Fin d → J => ∀ t : Fin (d / w),
          (fun s : Fin w => y ⟨t * w + s, block_lt had t s⟩) ≠
            fun s : Fin w => x ⟨i + s, (Nat.add_lt_add_left s.isLt _).trans_le h⟩)
        rw [Fintype.card_fin] at h1
        refine (le_of_eq h1).trans ?_
        rw [mul_comm N, pow_mul]
        exact pow_le_pow_left₀ (frac_nonneg _) (frac_blocks_ne_le hw had _) N
      · rw [ite_eq_right h]
        refine frac_le_of_forall_snd (pow_nonneg (hbase _) _) fun x => ?_
        simp only [Q, dite_eq_right h]
        have h1 := frac_forall_take_suffix_ne_le N (w - 1) x i
        rwa [one_div_pow] at h1
    /-- Step 4. Union bound: there are $d-w+1$ levels of the first kind and $w-1$ of the
    second. -/
    refine ((frac_exists_le Q).trans (Finset.sum_le_sum fun i _ => hQ i)).trans (le_of_eq ?_)
    have hcard1 : (Finset.univ.filter fun i : Fin d => (i : ℕ) + w ≤ d).card = d - w + 1 := by
      have e : (Finset.univ.filter fun i : Fin d => (i : ℕ) + w ≤ d) =
          Finset.univ.map (Fin.castLEEmb (show d - w + 1 ≤ d by omega)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi
          exact ⟨⟨i, by omega⟩, Fin.ext rfl⟩
        · rintro ⟨a, rfl⟩
          have := a.isLt
          simp only [Fin.castLEEmb_apply, Fin.val_castLE]
          omega
      rw [e, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Finset.univ.filter fun i : Fin d => ¬ (i : ℕ) + w ≤ d).card = w - 1 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (fun i : Fin d => (i : ℕ) + w ≤ d)
      rw [hcard1, Finset.card_univ, Fintype.card_fin] at h
      omega
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard1, hcard2, nsmul_eq_mul,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_sub hwd, Nat.cast_sub hw, Nat.cast_one]

/-- Windows: sufficient number of training theorems. -/
@[blueprint "thm:node-window-threshold"
  (statement := /-- Hence $N\ge\max\bigl\{\frac{n^w}{\lfloor d/w\rfloor}\log\frac{2d}\delta,\
    n^{w-1}\log\frac{2w}\delta\bigr\}$ suffices for success probability $1-\delta$
    if $c_j\ge1$. -/)]
theorem window_threshold {c : ℕ → ℕ} (hc : ∀ j, 0 < c j) {d w N : ℕ} (hw : 0 < w)
    (hwd : w ≤ d) (θ : J → A) {δ : ℝ} (hδ : 0 < δ)
    (h1 : (Fintype.card J : ℝ) ^ w / ((d / w : ℕ) : ℝ) * Real.log (2 * d / δ) ≤ N)
    (h2 : (Fintype.card J : ℝ) ^ (w - 1) * Real.log (2 * w / δ) ≤ N) :
    1 - δ ≤ frac (fun p : (Fin N → Fin d → J) × (Fin d → J) =>
        NodeSucc (fun (ν : Node c d) y => window w (suffix y ν.1)) memNode θ p.1 p.2) := by
  have hn1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hwd' : (w : ℝ) ≤ d := by exact_mod_cast hwd
  have hq : (0 : ℝ) < ((d / w : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hwd hw
  have hbase : ∀ l : ℕ, (0 : ℝ) ≤ 1 - 1 / (Fintype.card J : ℝ) ^ l := fun l => by
    have h := one_le_pow₀ hn1 (n := l)
    have := (div_le_one (zero_lt_one.trans_le h)).mpr h
    linarith
  /-- Step 1. The first term is at most $d(1-n^{-w})^{N\lfloor d/w\rfloor}\le\delta/2$. -/
  have hM : (Fintype.card J : ℝ) ^ w * Real.log (2 * d / δ) ≤ ((N * (d / w) : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    calc (Fintype.card J : ℝ) ^ w * Real.log (2 * d / δ)
        = (Fintype.card J : ℝ) ^ w / ((d / w : ℕ) : ℝ) * Real.log (2 * d / δ)
            * ((d / w : ℕ) : ℝ) := by field_simp
      _ ≤ N * ((d / w : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h1 hq.le
  have t1 := mul_one_sub_pow_le_of_log (by linarith : (0 : ℝ) < 2 * d) (one_le_pow₀ hn1) hδ hM
  have t1' : ((d - w + 1 : ℝ)) * (1 - 1 / (Fintype.card J : ℝ) ^ w) ^ (N * (d / w))
      ≤ d * (1 - 1 / (Fintype.card J : ℝ) ^ w) ^ (N * (d / w)) :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hbase _) _)
  /-- Step 2. The second term is at most $w(1-n^{-(w-1)})^N\le\delta/2$. -/
  have t2 := mul_one_sub_pow_le_of_log (by linarith : (0 : ℝ) < 2 * w) (one_le_pow₀ hn1) hδ h2
  have t2' : (w - 1 : ℝ) * (1 - 1 / (Fintype.card J : ℝ) ^ (w - 1)) ^ N
      ≤ w * (1 - 1 / (Fintype.card J : ℝ) ^ (w - 1)) ^ N :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hbase _) _)
  have h := window_success_ge (J := J) hc (N := N) hw hwd θ
  linarith

/-- Windows that also show the level: sufficient number of training theorems. -/
@[blueprint "thm:node-pos-window-threshold"
  (statement := /-- If the representation also shows the level, $N\ge n^w\log\frac d\delta$
    suffices. -/)]
theorem posWindow_threshold {c : ℕ → ℕ} {d w N : ℕ} (hw : 0 < w) (hd : 0 < d) (θ : J → A) {δ : ℝ}
    (hδ : 0 < δ) (hN : (Fintype.card J : ℝ) ^ w * Real.log (d / δ) ≤ N) :
    1 - δ ≤ frac (fun p : (Fin N → Fin d → J) × (Fin d → J) =>
        NodeSucc (fun (ν : Node c d) y => posWindow w (suffix y ν.1)) memNode θ p.1 p.2) := by
  have hn1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine one_sub_le_frac (q := fun p => ¬ RepSeen (posWindow w) p.1 p.2) ?_ ?_
  · /-- Step 1. Equal values of the representation have equal levels, so the training theorem has
    the same value at the same node. -/
    intro p hp hseen
    refine hp (nodeSucc_memNode_of_seen (fun μ ν y x h =>
      active_eq_of_head (ρ := posWindow w) (posWindow_head hw) h) θ fun ν => ?_)
    obtain ⟨k, j, hk⟩ := hseen ν.1
    have hlen : (suffix (p.1 k) j).length = (suffix p.2 ν.1).length := congrArg Prod.fst hk
    rw [suffix_length, suffix_length] at hlen
    have hj : j = ν.1 := by
      apply Fin.ext
      have := j.isLt
      have := ν.1.isLt
      omega
    rw [hj] at hk
    exact ⟨k, ν, hk⟩
  · /-- Step 2. The failure probability is at most $d(1-n^{-w})^N\le\delta$. -/
    have h1 := (posWindow_upper_bound (J := J) d N w).1
    rw [one_div_pow] at h1
    exact h1.trans (mul_one_sub_pow_le_of_log hd' (one_le_pow₀ hn1) hδ hN)

end Upper

end LeanStatProve.Hier
