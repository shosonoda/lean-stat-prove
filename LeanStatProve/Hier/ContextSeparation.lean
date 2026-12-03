import LeanStatProve.Hier.Setting.Context

/-!
# A sample-complexity separation when blocks recur in different contexts

Theorems are lists of `m` blocks with types in `J` (`n = |J|`), the teacher's action for a
block depends on its type only (a hidden table `θ : J → A`, `K = |A|`), training and test
theorems are uniform and independent, and `θ` is uniform.

* `flat_exact_lower_bound`: every flat exact-match prover that may try `B` actions at an
  unseen state succeeds with probability at most `N / n ^ m + B / K`.
* `hier_exact_upper_bound`: the block-local exact-match prover fails with probability at
  most `m (1 - 1 / n) ^ (N m)`.
* `context_separation`: the resulting sample thresholds, `(1 - δ - B / K) n ^ m ≤ N` against
  `N ≥ (n / m) log (m / δ)`.
* `tableSystem_reachIn_iff`: both success events are success of exhaustive list search in
  the flat verifier system of the rule table.

The first part of the file collects the elementary counting rules for the uniform
probability `frac` (monotonicity, union bound, averaging over a factor of a product,
independence of coordinates).
-/

open Set

namespace LeanStatProve.Hier

/-! ### Counting with `frac` -/

section Frac

variable {α β ι : Type*}

@[blueprint "lem:frac-eq-card-filter"
  (statement := /-- For a decidable predicate $p$ on a finite type $\alpha$,
    $\mathrm{frac}(p)=|\{a\in\alpha: p(a)\}|/|\alpha|$, where the set is a finite set
    (a \texttt{Finset}). -/)]
theorem frac_eq_card_filter [Fintype α] (p : α → Prop) [DecidablePred p] :
    frac p = ((Finset.univ.filter p).card : ℝ) / Fintype.card α := by
  unfold frac
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

@[blueprint "lem:frac-eq-sum"
  (statement := /-- For a predicate $p$ on a finite type $\alpha$,
    $\mathrm{frac}(p)=\frac1{|\alpha|}\sum_{a\in\alpha}\mathbf 1[p(a)]$. -/)]
theorem frac_eq_sum [Fintype α] (p : α → Prop) [DecidablePred p] :
    frac p = (∑ a, if p a then (1 : ℝ) else 0) / Fintype.card α := by
  rw [frac_eq_card_filter, Finset.sum_boole]

@[blueprint "lem:frac-nonneg"
  (statement := /-- $\mathrm{frac}(p)\ge 0$. -/)]
theorem frac_nonneg [Fintype α] (p : α → Prop) : 0 ≤ frac p := by
  unfold frac
  positivity

@[blueprint "lem:frac-mono"
  (statement := /-- \emph{Monotonicity.} If $p(a)$ implies $q(a)$ for every $a$, then
    $\mathrm{frac}(p)\le\mathrm{frac}(q)$. -/)]
theorem frac_mono [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : frac p ≤ frac q := by
  classical
  rw [frac_eq_sum p, frac_eq_sum q]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  by_cases hp : p a
  · rw [ite_eq_left hp, ite_eq_left (h a hp)]
  · rw [ite_eq_right hp]
    split_ifs <;> norm_num

@[blueprint "lem:frac-or-le"
  (statement := /-- \emph{Union bound for two events.}
    $\mathrm{frac}(p\lor q)\le\mathrm{frac}(p)+\mathrm{frac}(q)$. -/)]
theorem frac_or_le [Fintype α] (p q : α → Prop) :
    frac (fun a => p a ∨ q a) ≤ frac p + frac q := by
  classical
  rw [frac_eq_sum p, frac_eq_sum q, frac_eq_sum (fun a => p a ∨ q a), ← add_div,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]

@[blueprint "lem:frac-exists-le"
  (statement := /-- \emph{Union bound.} For a finite family of predicates $p_i$,
    $\mathrm{frac}(\exists i,\ p_i)\le\sum_i\mathrm{frac}(p_i)$. -/)]
theorem frac_exists_le [Fintype α] [Fintype ι] (p : ι → α → Prop) :
    frac (fun a => ∃ i, p i a) ≤ ∑ i, frac (p i) := by
  classical
  simp only [frac_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  by_cases h : ∃ i, p i a
  · obtain ⟨i, hi⟩ := h
    rw [ite_eq_left ⟨i, hi⟩]
    calc (1 : ℝ) = if p i a then 1 else 0 := by rw [ite_eq_left hi]
      _ ≤ ∑ i, if p i a then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun i => if p i a then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

@[blueprint "lem:frac-prod-fst"
  (statement := /-- \emph{Averaging over the first factor.} For a predicate $p$ on
    $\alpha\times\beta$,
    $\mathrm{frac}(p)=\frac1{|\alpha|}\sum_{a\in\alpha}\mathrm{frac}(p(a,\cdot))$. -/)]
theorem frac_prod_eq_sum_fst [Fintype α] [Fintype β] (p : α × β → Prop) :
    frac p = (∑ a, frac (fun b => p (a, b))) / Fintype.card α := by
  classical
  simp only [frac_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm (Fintype.card β : ℝ)]

@[blueprint "lem:frac-prod-snd"
  (statement := /-- \emph{Averaging over the second factor.} For a predicate $p$ on
    $\alpha\times\beta$,
    $\mathrm{frac}(p)=\frac1{|\beta|}\sum_{b\in\beta}\mathrm{frac}(p(\cdot,b))$. -/)]
theorem frac_prod_eq_sum_snd [Fintype α] [Fintype β] (p : α × β → Prop) :
    frac p = (∑ b, frac (fun a => p (a, b))) / Fintype.card β := by
  classical
  simp only [frac_eq_sum]
  rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div]

@[blueprint "lem:frac-le-of-forall-fst"
  (statement := /-- Let $p$ be a predicate on $\alpha\times\beta$ and $c\ge 0$. If
    $\mathrm{frac}(p(a,\cdot))\le c$ for every $a\in\alpha$, then $\mathrm{frac}(p)\le c$. -/)]
theorem frac_le_of_forall_fst [Fintype α] [Fintype β] {p : α × β → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, frac (fun b => p (a, b)) ≤ c) : frac p ≤ c := by
  rw [frac_prod_eq_sum_fst]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    exact hc
  · have hpos' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos']
    calc ∑ a, frac (fun b => p (a, b)) ≤ ∑ _a : α, c := Finset.sum_le_sum fun a _ => h a
      _ = c * Fintype.card α := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

@[blueprint "lem:frac-le-of-forall-snd"
  (statement := /-- Let $p$ be a predicate on $\alpha\times\beta$ and $c\ge 0$. If
    $\mathrm{frac}(p(\cdot,b))\le c$ for every $b\in\beta$, then $\mathrm{frac}(p)\le c$. -/)]
theorem frac_le_of_forall_snd [Fintype α] [Fintype β] {p : α × β → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b, frac (fun a => p (a, b)) ≤ c) : frac p ≤ c := by
  rw [frac_prod_eq_sum_snd]
  rcases Nat.eq_zero_or_pos (Fintype.card β) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    exact hc
  · have hpos' : (0 : ℝ) < Fintype.card β := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos']
    calc ∑ b, frac (fun a => p (a, b)) ≤ ∑ _b : β, c := Finset.sum_le_sum fun b _ => h b
      _ = c * Fintype.card β := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

@[blueprint "lem:frac-exists-fst-le"
  (statement := /-- \emph{Averaging argument.} Let $p$ be a predicate on $\alpha\times\beta$
    with $\alpha$ nonempty. There is $a\in\alpha$ with
    $\mathrm{frac}(p(a,\cdot))\le\mathrm{frac}(p)$: some fibre is at most the average. -/)]
theorem exists_frac_fst_le [Fintype α] [Fintype β] [Nonempty α] (p : α × β → Prop) :
    ∃ a, frac (fun b => p (a, b)) ≤ frac p := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := α)).ne'
  have hsum : ∑ a, frac (fun b => p (a, b)) ≤ ∑ _a : α, frac p := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, frac_prod_eq_sum_fst p]
    apply le_of_eq
    field_simp
  obtain ⟨a, -, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨a, ha⟩

@[blueprint "lem:frac-comp-equiv"
  (statement := /-- \emph{Invariance under bijections.} For a bijection
    $e:\alpha\to\beta$ of finite types and a predicate $p$ on $\beta$,
    $\mathrm{frac}(p\circ e)=\mathrm{frac}(p)$. -/)]
theorem frac_comp_equiv [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop) :
    frac (fun a => p (e a)) = frac p := by
  have h1 : Nat.card {a // p (e a)} = Nat.card {b // p b} :=
    Nat.card_congr (e.subtypeEquiv (p := fun a => p (e a)) (q := p) fun _ => Iff.rfl)
  have h2 : Fintype.card α = Fintype.card β := Fintype.card_congr e
  change (Nat.card {a // p (e a)} : ℝ) / Fintype.card α
    = (Nat.card {b // p b} : ℝ) / Fintype.card β
  rw [h1, h2]

@[blueprint "lem:frac-mem-finset"
  (statement := /-- For a finite subset $D$ of a finite type $\alpha$,
    $\mathrm{frac}(a\in D)=|D|/|\alpha|$. -/)]
theorem frac_mem_finset [Fintype α] (D : Finset α) :
    frac (fun a : α => a ∈ D) = (D.card : ℝ) / Fintype.card α := by
  classical
  have hfilter : (Finset.univ.filter fun a : α => a ∈ D) = D := by
    ext a
    simp
  rw [frac_eq_card_filter, hfilter]

@[blueprint "lem:frac-ne"
  (statement := /-- For a point $a_0$ of a finite type $\alpha$,
    $\mathrm{frac}(a\ne a_0)=1-1/|\alpha|$. -/)]
theorem frac_ne [Fintype α] (a₀ : α) :
    frac (fun a : α => a ≠ a₀) = 1 - 1 / (Fintype.card α : ℝ) := by
  classical
  have hfilter : (Finset.univ.filter fun a : α => a ≠ a₀) = Finset.univ.erase a₀ := by
    ext a
    simp
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hne : (Fintype.card α : ℝ) ≠ 0 := by
    have : 0 < Fintype.card α := hpos
    exact_mod_cast this.ne'
  rw [frac_eq_card_filter, hfilter, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Nat.cast_sub hpos, Nat.cast_one, sub_div, div_self hne]

@[blueprint "lem:frac-forall-pi"
  (statement := /-- \emph{Independence of coordinates.} For a predicate $p$ on a finite type
    $\alpha$ and a finite index type $\iota$, the uniform probability on $\alpha^\iota$ that
    all coordinates satisfy $p$ is
    $\mathrm{frac}(\forall i,\ p(f_i))=\mathrm{frac}(p)^{|\iota|}$. -/)]
theorem frac_forall_pi [Fintype α] [Fintype ι] [DecidableEq ι] (p : α → Prop) :
    frac (fun f : ι → α => ∀ i, p (f i)) = frac p ^ Fintype.card ι := by
  classical
  have hfilter : (Finset.univ.filter fun f : ι → α => ∀ i, p (f i)) =
      Fintype.piFinset fun _ : ι => Finset.univ.filter p := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [frac_eq_card_filter, frac_eq_card_filter, hfilter, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Nat.cast_pow, Nat.cast_pow, div_pow]

@[blueprint "lem:frac-exists-eq-le"
  (statement := /-- For $N$ points $f_1,\dots,f_N$ of a finite type $\alpha$, a uniform
    point of $\alpha$ is one of them with probability at most $N/|\alpha|$. -/)]
theorem frac_exists_eq_le [Fintype α] {N : ℕ} (f : Fin N → α) :
    frac (fun a => ∃ n, f n = a) ≤ (N : ℝ) / Fintype.card α := by
  classical
  have hsub : (Finset.univ.filter fun a => ∃ n, f n = a) ⊆ Finset.univ.image f := by
    intro a ha
    obtain ⟨n, hn⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_image.mpr ⟨n, Finset.mem_univ _, hn⟩
  have hcard : (Finset.univ.filter fun a => ∃ n, f n = a).card ≤ N :=
    calc (Finset.univ.filter fun a => ∃ n, f n = a).card
        ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
      _ = N := by rw [Finset.card_univ, Fintype.card_fin]
  rw [frac_eq_card_filter]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

end Frac

variable {J A : Type*}

/-! ### List search in the flat system of a rule table -/

@[blueprint "lem:table-flat-step"
  (statement := /-- In the flat system of the rule table $\theta$, the action $a$ applied to
    the state $(g,\mathrm{rest})$ leads to the state $\mathrm{rest}$ if $a=\theta(g)$ and to
    the failure state otherwise. -/)]
theorem tableSystem_flat_step_cons [DecidableEq A] (θ : J → A) (g : J) (rest : List J) (a : A) :
    (tableSystem θ).flat.step (some (g :: rest)) a = if a = θ g then some rest else none := by
  change ((if a = θ g then some [] else none : Option (List J)).map (· ++ rest)) = _
  split_ifs <;> rfl

@[blueprint "lem:table-not-reach-none"
  (statement := /-- In the flat system of a rule table the failure state is absorbing and
    not solved: no list search proves it, whatever the budget. -/)]
theorem tableSystem_not_reachIn_none [DecidableEq A] (θ : J → A)
    (K : Option (List J) → Set A) (T : ℕ) : ¬ (tableSystem θ).flat.ReachIn K T none := by
  induction T with
  | zero =>
    intro h
    have h' : (none : Option (List J)) = some [] := Set.mem_singleton_iff.mp h
    cases h'
  | succ T ih =>
    intro h
    have h' : (none : Option (List J)) ∈ ({some []} : Set (Option (List J))) ∨
        ∃ a, a ∈ K none ∧ (tableSystem θ).flat.ReachIn K T none := h
    rcases h' with h0 | ⟨a, -, ha⟩
    · cases Set.mem_singleton_iff.mp h0
    · exact ih ha

@[blueprint "lem:table-reach-in-list"
  (statement := /-- In the flat system of the rule table $\theta$, list search with lists $K$
    proves the stack of goals $l=(g_0,\dots,g_{r-1})$ within $T\ge r$ steps if and only if
    $\theta(g_i)\in K((g_i,\dots,g_{r-1}))$ for all $i<r$. -/)]
theorem tableSystem_reachIn_list [DecidableEq A] (θ : J → A) (K : Option (List J) → Set A) :
    ∀ (l : List J) (T : ℕ), l.length ≤ T →
      ((tableSystem θ).flat.ReachIn K T (some l) ↔
        ∀ (i : ℕ) (hi : i < l.length), θ (l[i]) ∈ K (some (l.drop i))) := by
  intro l
  induction l with
  | nil =>
    intro T _
    constructor
    · intro _ i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro _
      cases T with
      | zero => exact Set.mem_singleton _
      | succ T => exact Or.inl (Set.mem_singleton _)
  | cons g rest ih =>
    intro T hT
    cases T with
    | zero => simp at hT
    | succ T =>
      have hT' : rest.length ≤ T := Nat.le_of_succ_le_succ hT
      /-- One step of the search from the state $(g,\mathrm{rest})$: the state is not
      solved, and the only action that does not lead to the failure state is $\theta(g)$,
      which leads to $\mathrm{rest}$. -/
      have hstep : (tableSystem θ).flat.ReachIn K (T + 1) (some (g :: rest)) ↔
          θ g ∈ K (some (g :: rest)) ∧ (tableSystem θ).flat.ReachIn K T (some rest) := by
        constructor
        · intro h
          have h' : some (g :: rest) ∈ ({some []} : Set (Option (List J))) ∨
              ∃ a, a ∈ K (some (g :: rest)) ∧
                (tableSystem θ).flat.ReachIn K T
                  ((tableSystem θ).flat.step (some (g :: rest)) a) := h
          rcases h' with h0 | ⟨a, haK, ha⟩
          · exact absurd (Set.mem_singleton_iff.mp h0) (by simp)
          · rw [tableSystem_flat_step_cons] at ha
            by_cases hag : a = θ g
            · rw [ite_eq_left hag] at ha
              exact ⟨hag ▸ haK, ha⟩
            · rw [ite_eq_right hag] at ha
              exact absurd ha (tableSystem_not_reachIn_none θ K T)
        · rintro ⟨hK, h⟩
          refine Or.inr ⟨θ g, hK, ?_⟩
          rw [tableSystem_flat_step_cons, ite_eq_left rfl]
          exact h
      /-- Conclude by the induction hypothesis for $\mathrm{rest}$, splitting the positions
      of $(g,\mathrm{rest})$ into the position $0$ and the positions $i+1$. -/
      rw [hstep, ih T hT']
      constructor
      · rintro ⟨h0, hs⟩ i hi
        cases i with
        | zero => exact h0
        | succ i => exact hs i (Nat.lt_of_succ_lt_succ hi)
      · intro h
        exact ⟨h 0 (Nat.succ_pos _), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩

@[blueprint "lem:table-reach-in"
  (statement := /-- In the flat system of the rule table $\theta$, list search with lists $K$
    proves the theorem $x=(x_0,\dots,x_{m-1})$ within $T\ge m$ steps if and only if the
    correct action of every block lies in the list of the state in which it is attacked:
    $\theta(x_i)\in K((x_i,\dots,x_{m-1}))$ for all $i$. -/)]
theorem tableSystem_reachIn_iff [DecidableEq A] (θ : J → A) (K : Option (List J) → Set A)
    {m T : ℕ} (hT : m ≤ T) (x : Fin m → J) :
    (tableSystem θ).flat.ReachIn K T (some (List.ofFn x)) ↔
      ∀ i : Fin m, θ (x i) ∈ K (some (suffix x i)) := by
  /-- Apply the statement for an arbitrary stack of goals to the list
  $(x_0,\dots,x_{m-1})$, which has length $m\le T$. -/
  have h := tableSystem_reachIn_list θ K (List.ofFn x) T (by simpa using hT)
  rw [h]
  /-- The $i$-th entry of the list is $x_i$ and the list without its first $i$ entries is
  the state $(x_i,\dots,x_{m-1})$. -/
  constructor
  · intro H i
    have := H i (by simp)
    simpa [suffix] using this
  · intro H i hi
    have hi' : i < m := by simpa using hi
    have := H ⟨i, hi'⟩
    simpa [suffix] using this

/-! ### Auxiliary statements on the two success events -/

@[blueprint "lem:flat-exact-succ-first"
  (statement := /-- Let $m\ge 1$. If the flat exact-match prover with default lists $d$
    succeeds on the test theorem $x$ (the event \texttt{FlatExactSucc}), then either $x$ is
    one of the training theorems or $\theta(x_0)\in d(x)$. Indeed the initial state of $x$ is
    the whole list $x$ of length $m$, and the states of a training theorem $x^{(n)}$ are its
    suffixes, of which only $x^{(n)}$ itself has length $m$. -/)]
theorem FlatExactSucc.first {m N : ℕ} (hm : 0 < m) {d : List J → Finset A} {θ : J → A}
    {xs : Fin N → Fin m → J} {x : Fin m → J} (h : FlatExactSucc d θ xs x) :
    (∃ n, xs n = x) ∨ θ (x ⟨0, hm⟩) ∈ d (List.ofFn x) := by
  rcases h ⟨0, hm⟩ with ⟨n, j, hnj⟩ | h0
  · left
    refine ⟨n, ?_⟩
    have hnj' : (List.ofFn (xs n)).drop j = List.ofFn x := hnj
    have hlen := congrArg List.length hnj'
    simp only [List.length_drop, List.length_ofFn] at hlen
    have hj : (j : ℕ) = 0 := by
      have := j.isLt
      omega
    rw [hj, List.drop_zero] at hnj'
    exact List.ofFn_injective hnj'
  · right
    exact h0

@[blueprint "lem:not-hier-exact-succ"
  (statement := /-- The block-local exact-match prover fails on $x$ if and only if some
    block type $x_i$ of $x$ occurs in no training theorem. -/)]
theorem not_hierExactSucc_iff {m N : ℕ} (xs : Fin N → Fin m → J) (x : Fin m → J) :
    ¬ HierExactSucc xs x ↔ ∃ i, ∀ n j, xs n j ≠ x i := by
  simp [HierExactSucc]

@[blueprint "lem:frac-eval-mem-le"
  (statement := /-- For a uniform rule table $\theta\in\mathcal A^{\mathcal J}$, a block type
    $j_0$ and a set $D$ of actions, $\mathbb P(\theta(j_0)\in D)\le|D|/|\mathcal A|$
    (the value $\theta(j_0)$ is uniform on $\mathcal A$). -/)]
theorem frac_eval_mem_le [Fintype J] [DecidableEq J] [Fintype A] (j₀ : J)
    (D : Finset A) :
    frac (fun θ : J → A => θ j₀ ∈ D) ≤ (D.card : ℝ) / Fintype.card A := by
  have h1 : frac (fun θ : J → A => θ j₀ ∈ D) =
      frac (fun q : A × ({j // j ≠ j₀} → A) => q.1 ∈ D) :=
    frac_comp_equiv (Equiv.funSplitAt j₀ A) (fun q => q.1 ∈ D)
  rw [h1]
  refine frac_le_of_forall_snd (by positivity) fun b => ?_
  exact (frac_mem_finset D).le

@[blueprint "lem:frac-forall-ne"
  (statement := /-- For $N$ independent uniform training theorems in $\mathcal J^m$ and a
    block type $j_0$, the probability that $j_0$ occurs in none of the $Nm$ blocks is
    $(1-1/n)^{Nm}$, $n=|\mathcal J|$. -/)]
theorem frac_forall_ne [Fintype J] (m N : ℕ) (j₀ : J) :
    frac (fun xs : Fin N → Fin m → J => ∀ n j, xs n j ≠ j₀)
      = (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m) := by
  have h1 := frac_forall_pi (ι := Fin N) (fun row : Fin m → J => ∀ j, row j ≠ j₀)
  have h2 := frac_forall_pi (ι := Fin m) (fun y : J => y ≠ j₀)
  rw [h1, h2, frac_ne j₀, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm m N]

/-! ### The separation -/

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]

@[blueprint "thm:context-flat-lower"
  (statement := /-- \emph{Lower bound for flat exact-match provers.} Let $m\ge 1$, let the
    rule table $\theta$ be uniform on $\mathcal A^{\mathcal J}$, and let the $N$ training
    theorems and the test theorem be independent and uniform on $\mathcal J^m$. For every
    family of default lists $d$ with $|d(s)|\le B$,
    \[
      \mathbb P(\text{the flat exact-match prover succeeds})\le\frac{N}{n^m}+\frac{B}{K},
      \qquad n=|\mathcal J|,\ K=|\mathcal A| .
    \]
    Indeed the initial state of the test theorem is the theorem itself, which occurs among
    the training theorems with probability at most $N/n^m$; otherwise the prover must hit
    $\theta(x_0)$, which is uniform and independent of everything it has seen, with one of
    at most $B$ tries. -/)]
theorem flat_exact_lower_bound {m N B : ℕ} (hm : 0 < m) (d : List J → Finset A)
    (hd : ∀ l, (d l).card ≤ B) :
    frac (fun p : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
        FlatExactSucc d p.1 p.2.1 p.2.2)
      ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m + (B : ℝ) / Fintype.card A := by
  have hc1 : (0 : ℝ) ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m := by positivity
  have hc2 : (0 : ℝ) ≤ (B : ℝ) / Fintype.card A := by positivity
  /-- Step 1. The test theorem $x$ is one of the $N$ training theorems with probability at
  most $N/n^m$: for fixed $\theta$ and fixed training theorems, at most $N$ of the $n^m$
  values of $x$ qualify. -/
  have h1 : frac (fun p : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
      ∃ n, p.2.1 n = p.2.2) ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m := by
    refine frac_le_of_forall_fst hc1 fun θ => ?_
    refine frac_le_of_forall_fst hc1 fun xs => ?_
    have h := frac_exists_eq_le (xs : Fin N → Fin m → J)
    have hX : Fintype.card (Fin m → J) = Fintype.card J ^ m := by simp
    rw [hX, Nat.cast_pow] at h
    exact h
  /-- Step 2. The default list of the initial state contains $\theta(x_0)$ with probability
  at most $B/K$: for fixed training and test theorems the list $d(x)$ is fixed, has at most
  $B$ elements, and $\theta(x_0)$ is uniform on $\mathcal A$. -/
  have h2 : frac (fun p : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
      p.1 (p.2.2 ⟨0, hm⟩) ∈ d (List.ofFn p.2.2)) ≤ (B : ℝ) / Fintype.card A := by
    refine frac_le_of_forall_snd hc2 fun b => ?_
    refine (frac_eval_mem_le (b.2 ⟨0, hm⟩) (d (List.ofFn b.2))).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd _) (Nat.cast_nonneg _)
  /-- Step 3. Success requires one of the two events at the initial state (position $0$),
  so the union bound gives the claim. -/
  have h3 : frac (fun p : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
      FlatExactSucc d p.1 p.2.1 p.2.2)
      ≤ frac (fun p : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
        (∃ n, p.2.1 n = p.2.2) ∨ p.1 (p.2.2 ⟨0, hm⟩) ∈ d (List.ofFn p.2.2)) :=
    frac_mono fun p hp => FlatExactSucc.first hm hp
  have h4 := frac_or_le
    (fun p : (J → A) × (Fin N → Fin m → J) × (Fin m → J) => ∃ n, p.2.1 n = p.2.2)
    (fun p : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
      p.1 (p.2.2 ⟨0, hm⟩) ∈ d (List.ofFn p.2.2))
  exact h3.trans (h4.trans (add_le_add h1 h2))

@[blueprint "thm:context-flat-lower-exists"
  (statement := /-- \emph{Worst-case form.} For every family of default lists $d$ with
    $|d(s)|\le B$ there is a rule table $\theta$ for which the flat exact-match prover
    succeeds with probability at most $N/n^m+B/K$ over the training and test theorems. -/)]
theorem exists_table_flat_exact_le [Nonempty A] {m N B : ℕ} (hm : 0 < m)
    (d : List J → Finset A) (hd : ∀ l, (d l).card ≤ B) :
    ∃ θ : J → A,
      frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => FlatExactSucc d θ p.1 p.2)
        ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m + (B : ℝ) / Fintype.card A := by
  /-- The probability over $(\theta,\text{training},\text{test})$ is the average over
  $\theta$ of the probabilities over $(\text{training},\text{test})$, so some rule table
  $\theta$ is at most the average, which is bounded by the lower-bound theorem. -/
  obtain ⟨θ, hθ⟩ := exists_frac_fst_le
    (fun p : (J → A) × (Fin N → Fin m → J) × (Fin m → J) => FlatExactSucc d p.1 p.2.1 p.2.2)
  exact ⟨θ, hθ.trans (flat_exact_lower_bound hm d hd)⟩

@[blueprint "thm:context-hier-upper"
  (statement := /-- \emph{Upper bound for the block-local exact-match prover.} Let the $N$
    training theorems and the test theorem be independent and uniform on $\mathcal J^m$,
    $n=|\mathcal J|\ge 1$. Then
    \[
      \mathbb P(\text{some block type of the test theorem was never seen})
        \le m\Bigl(1-\frac1n\Bigr)^{Nm}\le m\,e^{-Nm/n} .
    \] -/)]
theorem hier_exact_upper_bound [Nonempty J] (m N : ℕ) :
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc p.1 p.2)
      ≤ (m : ℝ) * (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m) ∧
    (m : ℝ) * (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m)
      ≤ (m : ℝ) * Real.exp (-((N : ℝ) * m / Fintype.card J)) := by
  have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hbase : (0 : ℝ) ≤ 1 - 1 / (Fintype.card J : ℝ) := by
    have h1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
    have h2 : (1 : ℝ) / Fintype.card J ≤ 1 := (div_le_one hn).mpr h1
    linarith
  constructor
  · /-- Step 1. For a fixed position $i$ and a fixed test theorem $x$, the block type $x_i$
    occurs in none of the $Nm$ independent uniform training blocks with probability
    $(1-1/n)^{Nm}$. -/
    have hfix : ∀ i : Fin m, frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
        ∀ n j, p.1 n j ≠ p.2 i) ≤ (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m) := by
      intro i
      refine frac_le_of_forall_snd (pow_nonneg hbase _) fun x => ?_
      exact (frac_forall_ne m N (x i)).le
    /-- Step 2. Failure means that some position $i$ has an unseen block type; the union
    bound over the $m$ positions gives the first inequality. -/
    have hunion : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc p.1 p.2)
        ≤ ∑ i : Fin m, frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
          ∀ n j, p.1 n j ≠ p.2 i) :=
      (frac_mono fun p hp => (not_hierExactSucc_iff p.1 p.2).mp hp).trans
        (frac_exists_le fun (i : Fin m) (p : (Fin N → Fin m → J) × (Fin m → J)) =>
          ∀ n j, p.1 n j ≠ p.2 i)
    calc frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc p.1 p.2)
        ≤ ∑ i : Fin m, frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
          ∀ n j, p.1 n j ≠ p.2 i) := hunion
      _ ≤ ∑ _i : Fin m, (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m) :=
        Finset.sum_le_sum fun i _ => hfix i
      _ = (m : ℝ) * (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · /-- Step 3. Since $0\le 1-1/n\le e^{-1/n}$, raising to the power $Nm$ gives
    $(1-1/n)^{Nm}\le e^{-Nm/n}$. -/
    have h1 : 1 - 1 / (Fintype.card J : ℝ) ≤ Real.exp (-(1 / (Fintype.card J : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (Fintype.card J : ℝ)))
      linarith
    have h2 : (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m)
        ≤ Real.exp (-((N : ℝ) * m / Fintype.card J)) :=
      calc (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m)
          ≤ Real.exp (-(1 / (Fintype.card J : ℝ))) ^ (N * m) := pow_le_pow_left₀ hbase h1 _
        _ = Real.exp (((N * m : ℕ) : ℝ) * (-(1 / (Fintype.card J : ℝ)))) :=
          (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((N : ℝ) * m / Fintype.card J)) := by
          congr 1
          push_cast
          ring
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)

@[blueprint "thm:context-separation"
  (statement := /-- \emph{Sample-complexity separation.} In the family above, with
    $n=|\mathcal J|$ block types, $m\ge 1$ blocks per theorem, $K=|\mathcal A|$ actions and a
    search budget of $B$ tries at an unseen state:
    \begin{enumerate}
      \item if a flat exact-match prover succeeds with probability at least $1-\delta$
        (on average over the rule table), then $N\ge(1-\delta-B/K)\,n^m$;
      \item if $N\ge\frac nm\log\frac m\delta$, the block-local exact-match prover succeeds
        with probability at least $1-\delta$ for every rule table.
    \end{enumerate}
    The same learner, applied to the decomposed representation, needs exponentially (in the
    number $m$ of blocks) fewer training theorems. -/)]
theorem context_separation [Nonempty J] {m N B : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    (∀ d : List J → Finset A, (∀ l, (d l).card ≤ B) →
        1 - δ ≤ frac (fun p : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
          FlatExactSucc d p.1 p.2.1 p.2.2) →
        (1 - δ - (B : ℝ) / Fintype.card A) * (Fintype.card J : ℝ) ^ m ≤ N) ∧
      ((Fintype.card J : ℝ) / m * Real.log (m / δ) ≤ N →
        frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc p.1 p.2) ≤ δ) := by
  have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · intro d hd hsucc
    /-- Part 1. By the lower bound, $1-\delta\le N/n^m+B/K$; multiply by $n^m>0$. -/
    have hub := flat_exact_lower_bound (N := N) hm d hd
    have hpow : (0 : ℝ) < (Fintype.card J : ℝ) ^ m := pow_pos hn m
    have h1 : 1 - δ - (B : ℝ) / Fintype.card A ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m := by
      linarith
    exact (le_div_iff₀ hpow).mp h1
  · intro hN
    /-- Part 2. By the upper bound the failure probability is at most $m\,e^{-Nm/n}$. -/
    have hub := hier_exact_upper_bound (J := J) m N
    refine (hub.1.trans hub.2).trans ?_
    have hmδ : (0 : ℝ) < m / δ := div_pos hm' hδ
    /-- The assumption $N\ge\frac nm\log\frac m\delta$ gives $\log\frac m\delta\le Nm/n$,
    hence $e^{-Nm/n}\le e^{-\log(m/\delta)}=\delta/m$. -/
    have hlog : Real.log (m / δ) ≤ (N : ℝ) * m / Fintype.card J := by
      have h := mul_le_mul_of_nonneg_right hN (div_pos hm' hn).le
      have e : (Fintype.card J : ℝ) / m * Real.log (m / δ) * (m / Fintype.card J)
          = Real.log (m / δ) := by
        field_simp
      rw [e] at h
      calc Real.log (m / δ) ≤ N * (m / Fintype.card J) := h
        _ = N * m / Fintype.card J := by ring
    have hexp : Real.exp (-((N : ℝ) * m / Fintype.card J)) ≤ δ / m :=
      calc Real.exp (-((N : ℝ) * m / Fintype.card J))
          ≤ Real.exp (-Real.log (m / δ)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
        _ = (m / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hmδ]
        _ = δ / m := inv_div _ _
    calc (m : ℝ) * Real.exp (-((N : ℝ) * m / Fintype.card J)) ≤ m * (δ / m) :=
          mul_le_mul_of_nonneg_left hexp hm'.le
      _ = δ := by field_simp

end LeanStatProve.Hier
