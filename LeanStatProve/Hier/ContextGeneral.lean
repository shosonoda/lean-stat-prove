import LeanStatProve.Hier.Setting.ContextGeneral
import LeanStatProve.Hier.ContextSeparation

/-!
# The context separation for an arbitrary distribution of block types

`LeanStatProve.Hier.ContextSeparation` treats theorems whose block types are uniform on a
finite set `J`. Here the block types are independent draws from an arbitrary probability
vector `p` on `J` (for example a heavy-tailed, Zipf-like distribution of lemmas); the rule
table `θ : J → A` is still uniform.

* `flat_exact_lower_bound_general`: every flat exact-match prover that may try `B` actions
  at an unseen state succeeds with probability at most `N (∑ j, p j ^ 2) ^ m + B / K`. The
  number `n ^ m` of contexts of the uniform case is replaced by the inverse collision
  probability `(∑ j, p j ^ 2) ^ (-m) = exp (m H₂(p))` (`inv_sum_sq_pow_eq_exp`).
* `hier_exact_upper_bound_general`: the block-local exact-match prover fails with
  probability at most `m ∑ j, p j (1 - p j) ^ (N m) ≤ m |J| / (N m + 1) ≤ |J| / N`.
* `context_separation_general`: the resulting sample thresholds,
  `N ≥ (1 - δ - B / K) / (∑ j, p j ^ 2) ^ m` against `N ≥ |J| / δ`.
* `wprob_uniformWeight`, `flat_exact_lower_bound_of_general`,
  `hier_exact_upper_bound_of_general`: for the uniform `p` the weighted probability is the
  counting probability `frac`, and the two bounds are the bounds of the uniform case.

The first part of the file collects the elementary rules for the weighted probability
`wprob` (monotonicity, union bound, product weights, marginals and independence of
coordinates), mirroring the rules for `frac`.
-/

namespace LeanStatProve.Hier

/-! ### Counting with `wprob` -/

section Wprob

variable {α β ι : Type*}

@[blueprint "lem:wprob-eq-sum"
  (statement := /-- For a decidable predicate $q$ on a finite type $\alpha$ and a weight
    $w$, $\mathrm{wprob}_w(q)=\sum_{a\in\alpha}\mathbf 1[q(a)]\,w(a)$, whatever the decision
    procedure of $q$. -/)]
theorem wprob_eq_sum [Fintype α] (w : α → ℝ) (q : α → Prop) [DecidablePred q] :
    wprob w q = ∑ a, if q a then w a else 0 := by
  unfold wprob
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : q a <;> simp [h]

@[blueprint "lem:wprob-nonneg"
  (statement := /-- If $w\ge 0$ then $\mathrm{wprob}_w(q)\ge 0$. -/)]
theorem wprob_nonneg [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (q : α → Prop) :
    0 ≤ wprob w q := by
  classical
  rw [wprob_eq_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · exact hw a
  · exact le_rfl

@[blueprint "lem:wprob-mono"
  (statement := /-- \emph{Monotonicity.} Let $w\ge 0$. If $q(a)$ implies $r(a)$ for every
    $a$, then $\mathrm{wprob}_w(q)\le\mathrm{wprob}_w(r)$. -/)]
theorem wprob_mono [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) {q r : α → Prop}
    (h : ∀ a, q a → r a) : wprob w q ≤ wprob w r := by
  classical
  rw [wprob_eq_sum w q, wprob_eq_sum w r]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hq : q a
  · rw [ite_eq_left hq, ite_eq_left (h a hq)]
  · rw [ite_eq_right hq]
    split_ifs
    · exact hw a
    · exact le_rfl

@[blueprint "lem:wprob-or-le"
  (statement := /-- \emph{Union bound for two events.} If $w\ge 0$ then
    $\mathrm{wprob}_w(q\lor r)\le\mathrm{wprob}_w(q)+\mathrm{wprob}_w(r)$. -/)]
theorem wprob_or_le [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (q r : α → Prop) :
    wprob w (fun a => q a ∨ r a) ≤ wprob w q + wprob w r := by
  classical
  rw [wprob_eq_sum w q, wprob_eq_sum w r, wprob_eq_sum w (fun a => q a ∨ r a),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hwa := hw a
  by_cases hq : q a <;> by_cases hr : r a <;> simp [hq, hr, hwa]

@[blueprint "lem:wprob-exists-le"
  (statement := /-- \emph{Union bound.} If $w\ge 0$ then for a finite family of predicates
    $q_i$, $\mathrm{wprob}_w(\exists i,\ q_i)\le\sum_i\mathrm{wprob}_w(q_i)$. -/)]
theorem wprob_exists_le [Fintype α] [Fintype ι] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (q : ι → α → Prop) : wprob w (fun a => ∃ i, q i a) ≤ ∑ i, wprob w (q i) := by
  classical
  simp only [wprob_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have hnn : ∀ i, 0 ≤ (if q i a then w a else 0) := fun i => by
    split_ifs
    · exact hw a
    · exact le_rfl
  by_cases h : ∃ i, q i a
  · rw [ite_eq_left h]
    obtain ⟨i, hi⟩ := h
    calc w a = if q i a then w a else 0 := (ite_eq_left hi).symm
      _ ≤ ∑ i, if q i a then w a else 0 :=
        Finset.single_le_sum (f := fun i => if q i a then w a else 0)
          (fun i _ => hnn i) (Finset.mem_univ i)
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun i _ => hnn i

@[blueprint "lem:wprob-true"
  (statement := /-- \emph{Total mass.} $\mathrm{wprob}_w(\mathrm{true})=\sum_a w(a)$; this
    is $1$ for a probability vector. -/)]
theorem wprob_true [Fintype α] (w : α → ℝ) : wprob w (fun _ => True) = ∑ a, w a := by
  classical
  rw [wprob_eq_sum]
  simp

@[blueprint "lem:wprob-le-one"
  (statement := /-- If $w\ge 0$ and $\sum_a w(a)\le 1$ then
    $\mathrm{wprob}_w(q)\le 1$. -/)]
theorem wprob_le_one [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a ≤ 1)
    (q : α → Prop) : wprob w q ≤ 1 :=
  ((wprob_mono hw fun _ _ => trivial).trans_eq (wprob_true w)).trans hsum

@[blueprint "lem:wprob-eq-point"
  (statement := /-- \emph{Point mass.} For a point $a_0$ of a finite type $\alpha$,
    $\mathrm{wprob}_w(a=a_0)=w(a_0)$. -/)]
theorem wprob_eq_point [Fintype α] (w : α → ℝ) (a₀ : α) :
    wprob w (fun a => a = a₀) = w a₀ := by
  classical
  rw [wprob_eq_sum]
  simp

@[blueprint "lem:wprob-not"
  (statement := /-- \emph{Complement.}
    $\mathrm{wprob}_w(\lnot q)=\sum_a w(a)-\mathrm{wprob}_w(q)$. -/)]
theorem wprob_not [Fintype α] (w : α → ℝ) (q : α → Prop) :
    wprob w (fun a => ¬ q a) = ∑ a, w a - wprob w q := by
  classical
  rw [eq_sub_iff_add_eq, wprob_eq_sum w q, wprob_eq_sum w (fun a => ¬ q a),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : q a <;> simp [h]

@[blueprint "lem:wprob-ne"
  (statement := /-- If $\sum_a w(a)=1$ then for a point $a_0$ of a finite type $\alpha$,
    $\mathrm{wprob}_w(a\ne a_0)=1-w(a_0)$. -/)]
theorem wprob_ne [Fintype α] {w : α → ℝ} (hsum : ∑ a, w a = 1) (a₀ : α) :
    wprob w (fun a => a ≠ a₀) = 1 - w a₀ := by
  have h := wprob_not w (fun a => a = a₀)
  rw [wprob_eq_point, hsum] at h
  exact h

/-! #### The uniform weight -/

@[blueprint "lem:wprob-uniform"
  (statement := /-- \emph{Consistency with the counting probability.} For the uniform
    weight $w(a)=1/|\alpha|$ on a finite type $\alpha$,
    $\mathrm{wprob}_w(q)=\mathrm{frac}(q)$ for every predicate $q$. -/)]
theorem wprob_uniformWeight [Fintype α] (q : α → Prop) :
    wprob (uniformWeight α) q = frac q := by
  classical
  rw [wprob_eq_sum, frac_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold uniformWeight
  by_cases h : q a <;> simp [h]

@[blueprint "lem:uniform-weight-nonneg"
  (statement := /-- The uniform weight is nonnegative. -/)]
theorem uniformWeight_nonneg [Fintype α] (a : α) : 0 ≤ uniformWeight α a := by
  unfold uniformWeight
  positivity

@[blueprint "lem:uniform-weight-sum"
  (statement := /-- The uniform weight on a nonempty finite type has total mass $1$. -/)]
theorem sum_uniformWeight [Fintype α] [Nonempty α] : ∑ a, uniformWeight α a = 1 := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := α)).ne'
  simp only [uniformWeight]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hne]

@[blueprint "lem:uniform-weight-sum-le"
  (statement := /-- The uniform weight on a finite type has total mass at most $1$ (it is
    $0$ on the empty type). -/)]
theorem sum_uniformWeight_le_one [Fintype α] : ∑ a, uniformWeight α a ≤ 1 := by
  rcases isEmpty_or_nonempty α with h | h
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact zero_le_one
  · exact sum_uniformWeight.le

/-! #### Product weights -/

@[blueprint "lem:prod-weight-nonneg"
  (statement := /-- If $u\ge 0$ and $v\ge 0$ then $u\otimes v\ge 0$. -/)]
theorem prodWeight_nonneg {u : α → ℝ} {v : β → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b)
    (c : α × β) : 0 ≤ prodWeight u v c :=
  mul_nonneg (hu c.1) (hv c.2)

@[blueprint "lem:prod-weight-sum"
  (statement := /-- \emph{Total mass of a product weight.}
    $\sum_{(a,b)}u(a)v(b)=\bigl(\sum_a u(a)\bigr)\bigl(\sum_b v(b)\bigr)$. -/)]
theorem sum_prodWeight [Fintype α] [Fintype β] (u : α → ℝ) (v : β → ℝ) :
    ∑ c, prodWeight u v c = (∑ a, u a) * ∑ b, v b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => rfl

@[blueprint "lem:wprob-prod-fst"
  (statement := /-- \emph{Conditioning on the first factor.} For a predicate $q$ on
    $\alpha\times\beta$,
    $\mathrm{wprob}_{u\otimes v}(q)=\sum_{a\in\alpha}u(a)\,\mathrm{wprob}_v(q(a,\cdot))$. -/)]
theorem wprob_prodWeight_fst [Fintype α] [Fintype β] (u : α → ℝ) (v : β → ℝ)
    (q : α × β → Prop) :
    wprob (prodWeight u v) q = ∑ a, u a * wprob v (fun b => q (a, b)) := by
  classical
  simp only [wprob_eq_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : q (a, b) <;> simp [h, prodWeight]

@[blueprint "lem:wprob-prod-snd"
  (statement := /-- \emph{Conditioning on the second factor.} For a predicate $q$ on
    $\alpha\times\beta$,
    $\mathrm{wprob}_{u\otimes v}(q)=\sum_{b\in\beta}v(b)\,\mathrm{wprob}_u(q(\cdot,b))$. -/)]
theorem wprob_prodWeight_snd [Fintype α] [Fintype β] (u : α → ℝ) (v : β → ℝ)
    (q : α × β → Prop) :
    wprob (prodWeight u v) q = ∑ b, v b * wprob u (fun a => q (a, b)) := by
  classical
  simp only [wprob_eq_sum]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : q (a, b) <;> simp [h, prodWeight, mul_comm]

@[blueprint "lem:wprob-le-of-forall-fst"
  (statement := /-- Let $q$ be a predicate on $\alpha\times\beta$, $u\ge 0$ with
    $\sum_a u(a)\le 1$ and $c\ge 0$. If $\mathrm{wprob}_v(q(a,\cdot))\le c$ for every
    $a\in\alpha$, then $\mathrm{wprob}_{u\otimes v}(q)\le c$. -/)]
theorem wprob_prodWeight_le_of_forall_fst [Fintype α] [Fintype β] {u : α → ℝ} {v : β → ℝ}
    (hu : ∀ a, 0 ≤ u a) (hsum : ∑ a, u a ≤ 1) {q : α × β → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, wprob v (fun b => q (a, b)) ≤ c) : wprob (prodWeight u v) q ≤ c := by
  rw [wprob_prodWeight_fst]
  calc ∑ a, u a * wprob v (fun b => q (a, b)) ≤ ∑ a, u a * c :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hu a)
    _ = (∑ a, u a) * c := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * c := mul_le_mul_of_nonneg_right hsum hc
    _ = c := one_mul c

@[blueprint "lem:wprob-le-of-forall-snd"
  (statement := /-- Let $q$ be a predicate on $\alpha\times\beta$, $v\ge 0$ with
    $\sum_b v(b)\le 1$ and $c\ge 0$. If $\mathrm{wprob}_u(q(\cdot,b))\le c$ for every
    $b\in\beta$, then $\mathrm{wprob}_{u\otimes v}(q)\le c$. -/)]
theorem wprob_prodWeight_le_of_forall_snd [Fintype α] [Fintype β] {u : α → ℝ} {v : β → ℝ}
    (hv : ∀ b, 0 ≤ v b) (hsum : ∑ b, v b ≤ 1) {q : α × β → Prop} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b, wprob u (fun a => q (a, b)) ≤ c) : wprob (prodWeight u v) q ≤ c := by
  rw [wprob_prodWeight_snd]
  calc ∑ b, v b * wprob u (fun a => q (a, b)) ≤ ∑ b, v b * c :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (hv b)
    _ = (∑ b, v b) * c := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * c := mul_le_mul_of_nonneg_right hsum hc
    _ = c := one_mul c

@[blueprint "lem:prod-weight-uniform"
  (statement := /-- The product of the uniform weights on $\alpha$ and $\beta$ is the
    uniform weight on $\alpha\times\beta$. -/)]
theorem prodWeight_uniformWeight [Fintype α] [Fintype β] :
    prodWeight (uniformWeight α) (uniformWeight β) = uniformWeight (α × β) := by
  funext c
  simp only [prodWeight, uniformWeight]
  rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]

/-! #### I.i.d. product weights -/

@[blueprint "lem:pi-weight-nonneg"
  (statement := /-- If $w\ge 0$ then $w^{\otimes\iota}\ge 0$. -/)]
theorem piWeight_nonneg [Fintype ι] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (f : ι → α) :
    0 ≤ piWeight w f :=
  Finset.prod_nonneg fun i _ => hw (f i)

@[blueprint "lem:pi-weight-sum"
  (statement := /-- \emph{Total mass of an i.i.d.\ product weight.}
    $\sum_{f\in\alpha^\iota}\prod_{i}w(f_i)=\bigl(\sum_a w(a)\bigr)^{|\iota|}$. -/)]
theorem sum_piWeight [Fintype α] [Fintype ι] [DecidableEq ι] (w : α → ℝ) :
    ∑ f : ι → α, piWeight w f = (∑ a, w a) ^ Fintype.card ι := by
  have h := Fintype.prod_sum (fun (_ : ι) (a : α) => w a)
  rw [Finset.prod_const, Finset.card_univ] at h
  exact h.symm

@[blueprint "lem:pi-weight-marginal-sum"
  (statement := /-- \emph{Marginal of one coordinate.} If $\sum_a w(a)=1$ then for every
    function $g$ on $\alpha$ and every coordinate $i$,
    $\sum_{f\in\alpha^\iota}w^{\otimes\iota}(f)\,g(f_i)=\sum_{a}w(a)\,g(a)$. -/)]
theorem sum_piWeight_mul_eval [Fintype α] [Fintype ι] [DecidableEq ι] {w : α → ℝ}
    (hw : ∑ a, w a = 1) (g : α → ℝ) (i : ι) :
    ∑ f : ι → α, piWeight w f * g (f i) = ∑ a, w a * g a := by
  /-- Write the summand as a product over the coordinates,
  $\prod_j w(f_j)\,g_j(f_j)$ with $g_i=g$ and $g_j=1$ for $j\ne i$. -/
  have hpt : ∀ f : ι → α,
      piWeight w f * g (f i) = ∏ j, (w (f j) * if j = i then g (f j) else 1) := by
    intro f
    unfold piWeight
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  /-- The factors of the coordinates $j\ne i$ sum to $\sum_a w(a)=1$. -/
  have hfac : ∀ j, j ≠ i → ∑ a, w a * (if j = i then g a else 1) = 1 := by
    intro j hj
    simp only [ite_eq_right hj, mul_one]
    exact hw
  /-- Exchange the sum over $f$ and the product over the coordinates. -/
  calc ∑ f : ι → α, piWeight w f * g (f i)
      = ∑ f : ι → α, ∏ j, (w (f j) * if j = i then g (f j) else 1) :=
        Finset.sum_congr rfl fun f _ => hpt f
    _ = ∏ j, ∑ a, w a * (if j = i then g a else 1) :=
        (Fintype.prod_sum (fun (j : ι) (a : α) => w a * if j = i then g a else 1)).symm
    _ = ∑ a, w a * (if i = i then g a else 1) := Fintype.prod_eq_single i hfac
    _ = ∑ a, w a * g a := by simp

@[blueprint "lem:wprob-pi-eval"
  (statement := /-- \emph{Marginalization.} If $\sum_a w(a)=1$ then a predicate that depends
    on one coordinate only has the probability of that coordinate:
    $\mathrm{wprob}_{w^{\otimes\iota}}(q(f_i))=\mathrm{wprob}_w(q)$. -/)]
theorem wprob_piWeight_eval [Fintype α] [Fintype ι] [DecidableEq ι] {w : α → ℝ}
    (hw : ∑ a, w a = 1) (q : α → Prop) (i : ι) :
    wprob (piWeight w) (fun f : ι → α => q (f i)) = wprob w q := by
  classical
  rw [wprob_eq_sum, wprob_eq_sum]
  calc ∑ f : ι → α, (if q (f i) then piWeight w f else 0)
      = ∑ f : ι → α, piWeight w f * (if q (f i) then 1 else 0) :=
        Finset.sum_congr rfl fun f _ => by by_cases h : q (f i) <;> simp [h]
    _ = ∑ a, w a * (if q a then 1 else 0) :=
        sum_piWeight_mul_eval hw (fun a => if q a then (1 : ℝ) else 0) i
    _ = ∑ a, if q a then w a else 0 :=
        Finset.sum_congr rfl fun a _ => by by_cases h : q a <;> simp [h]

@[blueprint "lem:wprob-pi-forall"
  (statement := /-- \emph{Independence of coordinates.} For a predicate $q$ on a finite type
    $\alpha$ and a finite index type $\iota$,
    $\mathrm{wprob}_{w^{\otimes\iota}}(\forall i,\ q(f_i))=\mathrm{wprob}_w(q)^{|\iota|}$. -/)]
theorem wprob_piWeight_forall [Fintype α] [Fintype ι] [DecidableEq ι] (w : α → ℝ)
    (q : α → Prop) :
    wprob (piWeight w) (fun f : ι → α => ∀ i, q (f i)) = wprob w q ^ Fintype.card ι := by
  classical
  rw [wprob_eq_sum, wprob_eq_sum]
  calc ∑ f : ι → α, (if ∀ i, q (f i) then piWeight w f else 0)
      = ∑ f : ι → α, ∏ i, (if q (f i) then w (f i) else 0) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases h : ∀ i, q (f i)
        · rw [ite_eq_left h]
          exact Finset.prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
        · rw [ite_eq_right h]
          push Not at h
          obtain ⟨i, hi⟩ := h
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
    _ = ∏ _i : ι, ∑ a, (if q a then w a else 0) :=
        (Fintype.prod_sum (fun (_ : ι) (a : α) => if q a then w a else 0)).symm
    _ = (∑ a, if q a then w a else 0) ^ Fintype.card ι := by
        rw [Finset.prod_const, Finset.card_univ]

@[blueprint "lem:pi-weight-uniform"
  (statement := /-- The i.i.d.\ product of the uniform weight on $\alpha$ is the uniform
    weight on $\alpha^\iota$. -/)]
theorem piWeight_uniformWeight [Fintype α] [Fintype ι] [DecidableEq ι] :
    (piWeight (uniformWeight α) : (ι → α) → ℝ) = uniformWeight (ι → α) := by
  funext f
  simp only [piWeight, uniformWeight]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, one_div_pow]

@[blueprint "lem:uniform-weight-fun"
  (statement := /-- The uniform weight of a function $f\in\alpha^\iota$ is
    $1/|\alpha|^{|\iota|}$; in particular a uniform rule table
    $\theta\in\mathcal A^{\mathcal J}$ has weight $1/K^{n}$. -/)]
theorem uniformWeight_fun [Fintype α] [Fintype ι] [DecidableEq ι] (f : ι → α) :
    uniformWeight (ι → α) f = 1 / (Fintype.card α : ℝ) ^ Fintype.card ι := by
  unfold uniformWeight
  rw [Fintype.card_fun, Nat.cast_pow]

end Wprob

/-! ### Probability vectors and the weights of theorems and samples -/

section Weights

variable {J : Type*} [Fintype J]

@[blueprint "lem:pmf-apply-le-one"
  (statement := /-- Every entry of a probability vector is at most $1$. -/)]
theorem IsPMF.apply_le_one {p : J → ℝ} (hp : IsPMF p) (j : J) : p j ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.single_le_sum (fun i _ => hp.nonneg i) (Finset.mem_univ j)

@[blueprint "lem:pmf-nonempty"
  (statement := /-- A finite type that carries a probability vector is nonempty. -/)]
theorem IsPMF.nonempty_type {p : J → ℝ} (hp : IsPMF p) : Nonempty J := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := hp.sum_eq_one
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
  exact zero_ne_one h1

@[blueprint "lem:pmf-sum-sq-pos"
  (statement := /-- The collision probability of a probability vector is positive:
    $\sum_j p(j)^2>0$. -/)]
theorem IsPMF.sum_sq_pos {p : J → ℝ} (hp : IsPMF p) : 0 < ∑ j, p j ^ 2 := by
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset J), (0 : ℝ) < p j := by
    apply Finset.exists_lt_of_sum_lt
    rw [Finset.sum_const_zero, hp.sum_eq_one]
    exact zero_lt_one
  exact Finset.sum_pos' (fun i _ => sq_nonneg (p i)) ⟨j, Finset.mem_univ j, pow_pos hj 2⟩

@[blueprint "lem:pmf-sum-sq-ge"
  (statement := /-- \emph{The uniform distribution minimizes the collision probability.}
    For a probability vector $p$ on a set of $n$ elements, $\sum_j p(j)^2\ge 1/n$
    (Cauchy--Schwarz), i.e.\ $H_2(p)\le\log n$. -/)]
theorem IsPMF.one_div_card_le_sum_sq {p : J → ℝ} (hp : IsPMF p) :
    1 / (Fintype.card J : ℝ) ≤ ∑ j, p j ^ 2 := by
  have hJ : Nonempty J := hp.nonempty_type
  have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := p)
  rw [hp.sum_eq_one, one_pow, Finset.card_univ] at h
  rw [div_le_iff₀ hn, mul_comm]
  exact h

@[blueprint "lem:pmf-uniform"
  (statement := /-- The uniform weight on a nonempty finite type is a probability
    vector. -/)]
theorem isPMF_uniformWeight [Nonempty J] : IsPMF (uniformWeight J) :=
  ⟨uniformWeight_nonneg, sum_uniformWeight⟩

@[blueprint "lem:uniform-sum-sq"
  (statement := /-- The collision probability of the uniform distribution on $n\ge 1$
    elements is $\sum_j(1/n)^2=1/n$. -/)]
theorem sum_sq_uniformWeight [Nonempty J] :
    ∑ j, uniformWeight J j ^ 2 = 1 / (Fintype.card J : ℝ) := by
  have hne : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := J)).ne'
  simp only [uniformWeight]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

@[blueprint "lem:thm-weight-pmf"
  (statement := /-- If $p$ is a probability vector on $\mathcal J$, then the weight
    $x\mapsto\prod_{i<m}p(x_i)$ of theorems is a probability vector on $\mathcal J^m$. -/)]
theorem isPMF_thmWeight {m : ℕ} {p : J → ℝ} (hp : IsPMF p) :
    IsPMF (thmWeight p : (Fin m → J) → ℝ) := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => hp.nonneg (x i), ?_⟩
  have h := sum_piWeight (ι := Fin m) p
  rw [hp.sum_eq_one, one_pow] at h
  exact h

@[blueprint "lem:sample-weight-pmf"
  (statement := /-- If $p$ is a probability vector on $\mathcal J$, then the weight of
    training samples is a probability vector on $(\mathcal J^m)^N$. -/)]
theorem isPMF_sampleWeight {m N : ℕ} {p : J → ℝ} (hp : IsPMF p) :
    IsPMF (sampleWeight p : (Fin N → Fin m → J) → ℝ) := by
  refine ⟨fun xs => Finset.prod_nonneg fun n _ =>
    Finset.prod_nonneg fun i _ => hp.nonneg (xs n i), ?_⟩
  have h := sum_piWeight (ι := Fin N) (thmWeight p : (Fin m → J) → ℝ)
  rw [(isPMF_thmWeight hp).sum_eq_one, one_pow] at h
  exact h

@[blueprint "lem:thm-weight-uniform"
  (statement := /-- For the uniform $p$ the weight of theorems is the uniform weight on
    $\mathcal J^m$. -/)]
theorem thmWeight_uniformWeight {m : ℕ} :
    (thmWeight (uniformWeight J) : (Fin m → J) → ℝ) = uniformWeight (Fin m → J) :=
  piWeight_uniformWeight

@[blueprint "lem:sample-weight-uniform"
  (statement := /-- For the uniform $p$ the weight of training samples is the uniform weight
    on $(\mathcal J^m)^N$. -/)]
theorem sampleWeight_uniformWeight {m N : ℕ} :
    (sampleWeight (uniformWeight J) : (Fin N → Fin m → J) → ℝ)
      = uniformWeight (Fin N → Fin m → J) := by
  have h1 : (sampleWeight (uniformWeight J) : (Fin N → Fin m → J) → ℝ)
      = piWeight (thmWeight (uniformWeight J)) := rfl
  rw [h1, thmWeight_uniformWeight, piWeight_uniformWeight]

@[blueprint "lem:wprob-sample-eval"
  (statement := /-- For a probability vector $p$, the $n$-th training theorem has the law of
    a theorem: $\mathbb P(x^{(n)}=x)=\prod_{i<m}p(x_i)$. -/)]
theorem wprob_sampleWeight_eval {m N : ℕ} {p : J → ℝ} (hp : IsPMF p) (n : Fin N)
    (x : Fin m → J) :
    wprob (sampleWeight p) (fun xs : Fin N → Fin m → J => xs n = x) = thmWeight p x := by
  have h := wprob_piWeight_eval (ι := Fin N) (w := (thmWeight p : (Fin m → J) → ℝ))
    (isPMF_thmWeight hp).sum_eq_one (fun y => y = x) n
  rw [wprob_eq_point (thmWeight p) x] at h
  exact h

@[blueprint "lem:wprob-collision"
  (statement := /-- \emph{Collision probability.} For a probability vector $p$, the
    probability that the $n$-th training theorem equals the test theorem is
    \[
      \sum_{x\in\mathcal J^m}\Bigl(\prod_{i<m}p(x_i)\Bigr)^2=\Bigl(\sum_j p(j)^2\Bigr)^m .
    \] -/)]
theorem wprob_collision {m N : ℕ} {p : J → ℝ} (hp : IsPMF p) (n : Fin N) :
    wprob (prodWeight (sampleWeight p) (thmWeight p))
        (fun c : (Fin N → Fin m → J) × (Fin m → J) => c.1 n = c.2)
      = (∑ j, p j ^ 2) ^ m := by
  /-- Condition on the test theorem $x$: the $n$-th training theorem equals $x$ with
  probability $\prod_i p(x_i)$, so the probability is $\sum_x\prod_i p(x_i)^2$; exchange the
  sum and the product. -/
  calc wprob (prodWeight (sampleWeight p) (thmWeight p))
        (fun c : (Fin N → Fin m → J) × (Fin m → J) => c.1 n = c.2)
      = ∑ x : Fin m → J, thmWeight p x
          * wprob (sampleWeight p) (fun xs : Fin N → Fin m → J => xs n = x) :=
        wprob_prodWeight_snd _ _ _
    _ = ∑ x : Fin m → J, thmWeight p x * thmWeight p x :=
        Finset.sum_congr rfl fun x _ => by rw [wprob_sampleWeight_eval hp n x]
    _ = ∑ x : Fin m → J, piWeight (fun j => p j ^ 2) x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold thmWeight piWeight
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => (sq (p (x i))).symm
    _ = (∑ j, p j ^ 2) ^ m := by rw [sum_piWeight, Fintype.card_fin]

@[blueprint "lem:wprob-forall-ne"
  (statement := /-- For $N$ independent training theorems with block types i.i.d.\ from a
    probability vector $p$ and a block type $j_0$, the probability that $j_0$ occurs in none
    of the $Nm$ blocks is $(1-p(j_0))^{Nm}$. -/)]
theorem wprob_sampleWeight_forall_ne {p : J → ℝ} (hp : IsPMF p) (m N : ℕ) (j₀ : J) :
    wprob (sampleWeight p) (fun xs : Fin N → Fin m → J => ∀ n j, xs n j ≠ j₀)
      = (1 - p j₀) ^ (N * m) := by
  have h1 := wprob_piWeight_forall (ι := Fin N) (thmWeight p : (Fin m → J) → ℝ)
    (fun row => ∀ j, row j ≠ j₀)
  have h2 := wprob_piWeight_forall (ι := Fin m) p (fun y : J => y ≠ j₀)
  rw [Fintype.card_fin] at h1
  rw [wprob_ne hp.sum_eq_one, Fintype.card_fin] at h2
  calc wprob (sampleWeight p) (fun xs : Fin N → Fin m → J => ∀ n j, xs n j ≠ j₀)
      = wprob (thmWeight p) (fun row : Fin m → J => ∀ j, row j ≠ j₀) ^ N := h1
    _ = ((1 - p j₀) ^ m) ^ N := congrArg (fun t : ℝ => t ^ N) h2
    _ = (1 - p j₀) ^ (N * m) := by rw [← pow_mul, mul_comm]

end Weights

@[blueprint "lem:mul-one-sub-pow-le"
  (statement := /-- For $0\le t\le 1$ and $M\in\mathbb N$, $t(1-t)^M\le\frac1{M+1}$.
    Indeed $(1-t)^M(1+Mt)\le(1-t)^M(1+t)^M=(1-t^2)^M\le 1$ by Bernoulli's inequality, and
    $t(M+1)\le 1+Mt$. -/)]
theorem mul_one_sub_pow_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (M : ℕ) :
    t * (1 - t) ^ M ≤ 1 / ((M : ℝ) + 1) := by
  have hB : 1 + (M : ℝ) * t ≤ (1 + t) ^ M := one_add_mul_le_pow (by linarith) M
  have hx : 0 ≤ (1 - t) ^ M := pow_nonneg (by linarith) M
  have hsq : (1 - t) ^ M * (1 + t) ^ M ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg t])
  have h3 : (1 - t) ^ M * (1 + (M : ℝ) * t) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hB hx).trans hsq
  have h4 : t * ((M : ℝ) + 1) ≤ 1 + (M : ℝ) * t := by nlinarith
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hM]
  calc t * (1 - t) ^ M * ((M : ℝ) + 1) = (1 - t) ^ M * (t * ((M : ℝ) + 1)) := by ring
    _ ≤ (1 - t) ^ M * (1 + (M : ℝ) * t) := mul_le_mul_of_nonneg_left h4 hx
    _ ≤ 1 := h3

/-! ### The separation for a general distribution of block types -/

variable {J A : Type*} [Fintype J]

@[blueprint "thm:context-flat-lower-general"
  (statement := /-- \emph{Lower bound for flat exact-match provers, general distribution of
    block types.} Let $m\ge 1$, let $p$ be a probability vector on $\mathcal J$, let the rule
    table $\theta$ be uniform on $\mathcal A^{\mathcal J}$, and let the block types of the
    $N$ training theorems and of the test theorem be independent draws from $p$
    (independent of $\theta$). For every family of default lists $d$ with $|d(s)|\le B$,
    \[
      \mathbb P(\text{the flat exact-match prover succeeds})
        \le N\Bigl(\sum_{j}p(j)^2\Bigr)^{m}+\frac{B}{K},\qquad K=|\mathcal A| .
    \]
    Indeed the initial state of the test theorem is the theorem itself, which equals a given
    training theorem with the collision probability
    $(\sum_j p(j)^2)^m=e^{-mH_2(p)}$; otherwise the prover must hit $\theta(x_0)$, which is
    uniform and independent of everything it has seen, with one of at most $B$ tries. The
    number $n^m$ of contexts of the uniform case is replaced by the effective number
    $e^{mH_2(p)}$, $H_2$ the R\'enyi entropy of order $2$. -/)]
theorem flat_exact_lower_bound_general [DecidableEq J] [Fintype A] {m N B : ℕ} (hm : 0 < m)
    {p : J → ℝ} (hp : IsPMF p) (d : List J → Finset A) (hd : ∀ l, (d l).card ≤ B) :
    wprob (prodWeight (uniformWeight (J → A)) (prodWeight (sampleWeight p) (thmWeight p)))
        (fun c : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
          FlatExactSucc d c.1 c.2.1 c.2.2)
      ≤ (N : ℝ) * (∑ j, p j ^ 2) ^ m + (B : ℝ) / Fintype.card A := by
  have hT : IsPMF (thmWeight p : (Fin m → J) → ℝ) := isPMF_thmWeight hp
  have hS : IsPMF (sampleWeight p : (Fin N → Fin m → J) → ℝ) := isPMF_sampleWeight hp
  have hV0 : ∀ b : (Fin N → Fin m → J) × (Fin m → J),
      0 ≤ prodWeight (sampleWeight p) (thmWeight p) b := prodWeight_nonneg hS.nonneg hT.nonneg
  have hV1 : ∑ b : (Fin N → Fin m → J) × (Fin m → J),
      prodWeight (sampleWeight p) (thmWeight p) b ≤ 1 := by
    rw [sum_prodWeight, hS.sum_eq_one, hT.sum_eq_one, one_mul]
  have hU0 : ∀ θ : J → A, 0 ≤ uniformWeight (J → A) θ := uniformWeight_nonneg
  have hU1 : ∑ θ : J → A, uniformWeight (J → A) θ ≤ 1 := sum_uniformWeight_le_one
  have hW0 : ∀ c : (J → A) × (Fin N → Fin m → J) × (Fin m → J),
      0 ≤ prodWeight (uniformWeight (J → A)) (prodWeight (sampleWeight p) (thmWeight p)) c :=
    prodWeight_nonneg hU0 hV0
  have hc1 : (0 : ℝ) ≤ (N : ℝ) * (∑ j, p j ^ 2) ^ m :=
    mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hp.sum_sq_pos.le m)
  have hc2 : (0 : ℝ) ≤ (B : ℝ) / Fintype.card A := by positivity
  /-- Step 1. The test theorem $x$ is one of the $N$ training theorems with probability at
  most $N(\sum_j p(j)^2)^m$: for every fixed $\theta$, union bound over the training
  theorems, each of which equals $x$ with the collision probability
  $\sum_x\prod_i p(x_i)^2=(\sum_j p(j)^2)^m$. -/
  have h1 : wprob
      (prodWeight (uniformWeight (J → A)) (prodWeight (sampleWeight p) (thmWeight p)))
      (fun c : (J → A) × (Fin N → Fin m → J) × (Fin m → J) => ∃ n, c.2.1 n = c.2.2)
      ≤ (N : ℝ) * (∑ j, p j ^ 2) ^ m := by
    refine wprob_prodWeight_le_of_forall_fst hU0 hU1 hc1 fun θ => ?_
    calc wprob (prodWeight (sampleWeight p) (thmWeight p))
          (fun b : (Fin N → Fin m → J) × (Fin m → J) => ∃ n, b.1 n = b.2)
        ≤ ∑ n : Fin N, wprob (prodWeight (sampleWeight p) (thmWeight p))
            (fun b : (Fin N → Fin m → J) × (Fin m → J) => b.1 n = b.2) :=
          wprob_exists_le hV0 _
      _ = ∑ _n : Fin N, (∑ j, p j ^ 2) ^ m :=
          Finset.sum_congr rfl fun n _ => wprob_collision hp n
      _ = (N : ℝ) * (∑ j, p j ^ 2) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  /-- Step 2. The default list of the initial state contains $\theta(x_0)$ with probability
  at most $B/K$: for fixed training and test theorems the list $d(x)$ is fixed, has at most
  $B$ elements, and $\theta(x_0)$ is uniform on $\mathcal A$. -/
  have h2 : wprob
      (prodWeight (uniformWeight (J → A)) (prodWeight (sampleWeight p) (thmWeight p)))
      (fun c : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
        c.1 (c.2.2 ⟨0, hm⟩) ∈ d (List.ofFn c.2.2)) ≤ (B : ℝ) / Fintype.card A := by
    refine wprob_prodWeight_le_of_forall_snd hV0 hV1 hc2 fun b => ?_
    rw [wprob_uniformWeight]
    refine (frac_eval_mem_le (b.2 ⟨0, hm⟩) (d (List.ofFn b.2))).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd _) (Nat.cast_nonneg _)
  /-- Step 3. Success requires one of the two events at the initial state (position $0$),
  so the union bound gives the claim. -/
  have h3 : wprob
      (prodWeight (uniformWeight (J → A)) (prodWeight (sampleWeight p) (thmWeight p)))
      (fun c : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
        FlatExactSucc d c.1 c.2.1 c.2.2)
      ≤ wprob
        (prodWeight (uniformWeight (J → A)) (prodWeight (sampleWeight p) (thmWeight p)))
        (fun c : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
          (∃ n, c.2.1 n = c.2.2) ∨ c.1 (c.2.2 ⟨0, hm⟩) ∈ d (List.ofFn c.2.2)) :=
    wprob_mono hW0 fun c hc => FlatExactSucc.first hm hc
  have h4 := wprob_or_le hW0
    (fun c : (J → A) × (Fin N → Fin m → J) × (Fin m → J) => ∃ n, c.2.1 n = c.2.2)
    (fun c : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
      c.1 (c.2.2 ⟨0, hm⟩) ∈ d (List.ofFn c.2.2))
  exact h3.trans (h4.trans (add_le_add h1 h2))

@[blueprint "thm:context-hier-upper-general"
  (statement := /-- \emph{Upper bound for the block-local exact-match prover, general
    distribution of block types.} Let $p$ be a probability vector on $\mathcal J$,
    $n=|\mathcal J|$, and let the block types of the $N$ training theorems and of the test
    theorem be independent draws from $p$. Then
    \[
      \mathbb P(\text{some block type of the test theorem was never seen})
        \le m\sum_{j}p(j)\bigl(1-p(j)\bigr)^{Nm}\le\frac{m\,n}{Nm+1},
    \]
    and the right-hand side is at most $n/N$ for $N\ge 1$. The second inequality holds
    because $t(1-t)^M\le 1/(M+1)$ for $0\le t\le 1$; it does not depend on $p$. -/)]
theorem hier_exact_upper_bound_general {p : J → ℝ} (hp : IsPMF p) (m N : ℕ) :
    wprob (prodWeight (sampleWeight p) (thmWeight p))
        (fun c : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc c.1 c.2)
      ≤ (m : ℝ) * ∑ j, p j * (1 - p j) ^ (N * m) ∧
    (m : ℝ) * ∑ j, p j * (1 - p j) ^ (N * m)
      ≤ (m : ℝ) * Fintype.card J / ((N : ℝ) * m + 1) ∧
    (0 < N → (m : ℝ) * Fintype.card J / ((N : ℝ) * m + 1) ≤ (Fintype.card J : ℝ) / N) := by
  have hT : IsPMF (thmWeight p : (Fin m → J) → ℝ) := isPMF_thmWeight hp
  have hS : IsPMF (sampleWeight p : (Fin N → Fin m → J) → ℝ) := isPMF_sampleWeight hp
  have hV0 : ∀ b : (Fin N → Fin m → J) × (Fin m → J),
      0 ≤ prodWeight (sampleWeight p) (thmWeight p) b := prodWeight_nonneg hS.nonneg hT.nonneg
  refine ⟨?_, ?_, ?_⟩
  · /-- Step 1. Fix a position $i$ and condition on the test theorem $x$: the block type
    $x_i$ occurs in none of the $Nm$ independent training blocks with probability
    $(1-p(x_i))^{Nm}$, and $x_i$ has law $p$. Hence the block type at position $i$ is unseen
    with probability $\sum_j p(j)(1-p(j))^{Nm}$. -/
    have hfix : ∀ i : Fin m, wprob (prodWeight (sampleWeight p) (thmWeight p))
        (fun c : (Fin N → Fin m → J) × (Fin m → J) => ∀ n j, c.1 n j ≠ c.2 i)
        = ∑ j, p j * (1 - p j) ^ (N * m) := by
      intro i
      calc wprob (prodWeight (sampleWeight p) (thmWeight p))
            (fun c : (Fin N → Fin m → J) × (Fin m → J) => ∀ n j, c.1 n j ≠ c.2 i)
          = ∑ x : Fin m → J, thmWeight p x
              * wprob (sampleWeight p)
                (fun xs : Fin N → Fin m → J => ∀ n j, xs n j ≠ x i) :=
            wprob_prodWeight_snd _ _ _
        _ = ∑ x : Fin m → J, thmWeight p x * (1 - p (x i)) ^ (N * m) :=
            Finset.sum_congr rfl fun x _ => by
              rw [wprob_sampleWeight_forall_ne hp m N (x i)]
        _ = ∑ j, p j * (1 - p j) ^ (N * m) :=
            sum_piWeight_mul_eval hp.sum_eq_one (fun j => (1 - p j) ^ (N * m)) i
    /-- Step 2. Failure means that some position $i$ has an unseen block type; the union
    bound over the $m$ positions gives the first inequality. -/
    have hunion : wprob (prodWeight (sampleWeight p) (thmWeight p))
        (fun c : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc c.1 c.2)
        ≤ ∑ i : Fin m, wprob (prodWeight (sampleWeight p) (thmWeight p))
          (fun c : (Fin N → Fin m → J) × (Fin m → J) => ∀ n j, c.1 n j ≠ c.2 i) :=
      (wprob_mono hV0 fun c hc => (not_hierExactSucc_iff c.1 c.2).mp hc).trans
        (wprob_exists_le hV0 fun (i : Fin m) (c : (Fin N → Fin m → J) × (Fin m → J)) =>
          ∀ n j, c.1 n j ≠ c.2 i)
    calc wprob (prodWeight (sampleWeight p) (thmWeight p))
          (fun c : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc c.1 c.2)
        ≤ ∑ i : Fin m, wprob (prodWeight (sampleWeight p) (thmWeight p))
          (fun c : (Fin N → Fin m → J) × (Fin m → J) => ∀ n j, c.1 n j ≠ c.2 i) := hunion
      _ = ∑ _i : Fin m, ∑ j, p j * (1 - p j) ^ (N * m) :=
        Finset.sum_congr rfl fun i _ => hfix i
      _ = (m : ℝ) * ∑ j, p j * (1 - p j) ^ (N * m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · /-- Step 3. Since $0\le p(j)\le 1$, every term satisfies
    $p(j)(1-p(j))^{Nm}\le 1/(Nm+1)$; sum over the $n$ block types. -/
    have hsum : ∑ j, p j * (1 - p j) ^ (N * m)
        ≤ (Fintype.card J : ℝ) / ((N : ℝ) * m + 1) :=
      calc ∑ j, p j * (1 - p j) ^ (N * m)
          ≤ ∑ _j : J, 1 / (((N * m : ℕ) : ℝ) + 1) :=
            Finset.sum_le_sum fun j _ =>
              mul_one_sub_pow_le (hp.nonneg j) (hp.apply_le_one j) (N * m)
        _ = (Fintype.card J : ℝ) / ((N : ℝ) * m + 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, mul_one_div]
    calc (m : ℝ) * ∑ j, p j * (1 - p j) ^ (N * m)
        ≤ (m : ℝ) * ((Fintype.card J : ℝ) / ((N : ℝ) * m + 1)) :=
          mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
      _ = (m : ℝ) * Fintype.card J / ((N : ℝ) * m + 1) := (mul_div_assoc _ _ _).symm
  · /-- Step 4. For $N\ge 1$, $mn/(Nm+1)\le n/N$ because $mnN\le n(Nm+1)$. -/
    intro hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hden : (0 : ℝ) < (N : ℝ) * m + 1 := by positivity
    have hn : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    rw [div_le_div_iff₀ hden hN']
    nlinarith

@[blueprint "lem:collision-renyi"
  (statement := /-- For a probability vector $p$ and $m\in\mathbb N$, the inverse collision
    probability of theorems is
    $\bigl(\sum_j p(j)^2\bigr)^{-m}=e^{mH_2(p)}$, with $H_2(p)=-\log\sum_j p(j)^2$ the
    R\'enyi entropy of order $2$. Since $H_2(p)\le\log n$, this effective number of contexts
    is at most $n^m$. -/)]
theorem inv_sum_sq_pow_eq_exp {p : J → ℝ} (hp : IsPMF p) (m : ℕ) :
    ((∑ j, p j ^ 2) ^ m)⁻¹ = Real.exp (m * renyiTwo p) := by
  unfold renyiTwo
  rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hp.sum_sq_pos, inv_pow]

@[blueprint "thm:context-separation-general"
  (statement := /-- \emph{Sample-complexity separation, general distribution of block
    types.} Let the block types be i.i.d.\ from a probability vector $p$ on $\mathcal J$,
    $n=|\mathcal J|$, with $m\ge 1$ blocks per theorem, $K=|\mathcal A|$ actions and a search
    budget of $B$ tries at an unseen state, and let $\delta>0$.
    \begin{enumerate}
      \item If a flat exact-match prover succeeds with probability at least $1-\delta$
        (on average over the rule table), then
        \[
          N\ge\frac{1-\delta-B/K}{(\sum_j p(j)^2)^m}=(1-\delta-B/K)\,e^{mH_2(p)} ,
        \]
        where $H_2$ is the R\'enyi entropy of order $2$: the inverse collision probability
        plays the role of $n^m$.
      \item If $N\ge n/\delta$, the block-local exact-match prover succeeds with probability
        at least $1-\delta$ for every rule table, whatever $p$.
    \end{enumerate}
    For the uniform $p$, $\sum_j p(j)^2=1/n$ and the first threshold is $(1-\delta-B/K)n^m$. -/)]
theorem context_separation_general [DecidableEq J] [Fintype A] {m N B : ℕ} (hm : 0 < m)
    {p : J → ℝ} (hp : IsPMF p) {δ : ℝ} (hδ : 0 < δ) :
    (∀ d : List J → Finset A, (∀ l, (d l).card ≤ B) →
        1 - δ ≤ wprob
          (prodWeight (uniformWeight (J → A)) (prodWeight (sampleWeight p) (thmWeight p)))
          (fun c : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
            FlatExactSucc d c.1 c.2.1 c.2.2) →
        (1 - δ - (B : ℝ) / Fintype.card A) / (∑ j, p j ^ 2) ^ m ≤ N) ∧
      ((Fintype.card J : ℝ) / δ ≤ N →
        wprob (prodWeight (sampleWeight p) (thmWeight p))
          (fun c : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc c.1 c.2) ≤ δ) := by
  constructor
  · intro d hd hsucc
    /-- Part 1. By the lower bound, $1-\delta\le N(\sum_j p(j)^2)^m+B/K$; divide by the
    collision probability $(\sum_j p(j)^2)^m>0$. -/
    have hub := flat_exact_lower_bound_general (N := N) hm hp d hd
    have hpow : 0 < (∑ j, p j ^ 2) ^ m := pow_pos hp.sum_sq_pos m
    rw [div_le_iff₀ hpow]
    linarith
  · intro hN
    /-- Part 2. A probability vector lives on a nonempty set, so $n\ge 1$ and
    $N\ge n/\delta>0$. By the upper bound the failure probability is at most
    $n/N\le\delta$. -/
    have hJ : Nonempty J := hp.nonempty_type
    have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
    have hN' : (0 : ℝ) < N := lt_of_lt_of_le (div_pos hn hδ) hN
    have hNpos : 0 < N := by exact_mod_cast hN'
    obtain ⟨h1, h2, h3⟩ := hier_exact_upper_bound_general hp m N
    refine h1.trans (h2.trans ((h3 hNpos).trans ?_))
    rw [div_le_iff₀ hδ] at hN
    rw [div_le_iff₀ hN', mul_comm]
    exact hN

@[blueprint "thm:context-flat-threshold-renyi"
  (statement := /-- \emph{The flat threshold in terms of the R\'enyi entropy.} In the
    setting of the separation theorem for a general distribution of block types, if a flat
    exact-match prover succeeds with probability at least $1-\delta$, then
    $N\ge(1-\delta-B/K)\,e^{mH_2(p)}$. -/)]
theorem flat_exact_threshold_renyi [DecidableEq J] [Fintype A] {m N B : ℕ} (hm : 0 < m)
    {p : J → ℝ} (hp : IsPMF p) {δ : ℝ} (d : List J → Finset A) (hd : ∀ l, (d l).card ≤ B)
    (hsucc : 1 - δ ≤ wprob
      (prodWeight (uniformWeight (J → A)) (prodWeight (sampleWeight p) (thmWeight p)))
      (fun c : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
        FlatExactSucc d c.1 c.2.1 c.2.2)) :
    (1 - δ - (B : ℝ) / Fintype.card A) * Real.exp (m * renyiTwo p) ≤ N := by
  have hub := flat_exact_lower_bound_general (N := N) hm hp d hd
  have hpow : 0 < (∑ j, p j ^ 2) ^ m := pow_pos hp.sum_sq_pos m
  rw [← inv_sum_sq_pow_eq_exp hp m, ← div_eq_mul_inv, div_le_iff₀ hpow]
  linarith

/-! ### The uniform distribution of block types -/

@[blueprint "thm:context-flat-lower-of-general"
  (statement := /-- \emph{The uniform case of the lower bound.} For the uniform
    $p(j)=1/n$ the weighted probability is the counting probability and
    $\sum_j p(j)^2=1/n$, so the general lower bound becomes the bound
    $N/n^m+B/K$ of the uniform case. -/)]
theorem flat_exact_lower_bound_of_general [DecidableEq J] [Fintype A] {m N B : ℕ} (hm : 0 < m)
    (d : List J → Finset A) (hd : ∀ l, (d l).card ≤ B) :
    frac (fun c : (J → A) × (Fin N → Fin m → J) × (Fin m → J) =>
        FlatExactSucc d c.1 c.2.1 c.2.2)
      ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m + (B : ℝ) / Fintype.card A := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · /-- If there is no block type, there is no theorem of length $m\ge 1$ and the
    probability is $0$. -/
    have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hcard : Fintype.card ((J → A) × (Fin N → Fin m → J) × (Fin m → J)) = 0 :=
      Fintype.card_eq_zero
    unfold frac
    rw [hcard, Nat.cast_zero, div_zero]
    positivity
  · /-- Otherwise apply the general lower bound to the uniform probability vector; the
    product of uniform weights is the uniform weight, whose weighted probability is the
    counting probability. -/
    have h := flat_exact_lower_bound_general (N := N) hm (isPMF_uniformWeight (J := J)) d hd
    rw [sampleWeight_uniformWeight, thmWeight_uniformWeight, prodWeight_uniformWeight,
      prodWeight_uniformWeight, wprob_uniformWeight, sum_sq_uniformWeight, one_div_pow,
      mul_one_div] at h
    exact h

@[blueprint "thm:context-hier-upper-of-general"
  (statement := /-- \emph{The uniform case of the upper bound.} For the uniform
    $p(j)=1/n$, $n\ge 1$, the general upper bound becomes
    $m\sum_j\frac1n(1-\frac1n)^{Nm}=m(1-\frac1n)^{Nm}$, the bound of the uniform case. -/)]
theorem hier_exact_upper_bound_of_general [Nonempty J] (m N : ℕ) :
    frac (fun c : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc c.1 c.2)
      ≤ (m : ℝ) * (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m) := by
  have hne : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := J)).ne'
  have h := (hier_exact_upper_bound_general (isPMF_uniformWeight (J := J)) m N).1
  have hsum : ∑ j : J, uniformWeight J j * (1 - uniformWeight J j) ^ (N * m)
      = (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m) := by
    simp only [uniformWeight]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_one_div,
      div_self hne, one_mul]
  rw [sampleWeight_uniformWeight, thmWeight_uniformWeight, prodWeight_uniformWeight,
    wprob_uniformWeight, hsum] at h
  exact h

end LeanStatProve.Hier
