import LeanStatProve.Hier.ContextGeneral

/-!
# The log-loss at values that do not occur in the training data

A randomized learner sees a test theorem `x` only through a representation `φ x` and returns a
probability vector on a finite set `A`, with which it predicts `T x`. If the learner is
permutation-equivariant in distribution and `φ x` does not occur in the training data, its answer
has the same distribution at all such `x`. Its expected log-loss is therefore at least the entropy
of `T` on the part of the theorems whose representation does not occur in the data.

The data are random: `data ξ`, where `ξ` has an arbitrary probability vector `π` on a finite type
`Ξ` and is independent of the test theorem, whose probability vector is `μ`. This includes `N`
independent training theorems with distribution `μ` (`logloss_iid_ge`), and training theorems
with another distribution than the test theorem, for example a fixed training set that the test
theorems avoid.

Definitions:

* `eLogLoss q`: the log-loss `-log q` with values in `ℝ≥0∞`, infinite at `q = 0`.
* `IsLawEquivariant P L`: permutation-equivariance in distribution of a randomized learner whose
  answers are vectors `A → ℝ`.
* `Occurs D z`: the value `z` occurs in the data `D`.
* `weightedEntropy w`: the entropy `u H(w / u)` of a weight vector `w` of total mass `u`.
* `recurrenceProb π μ φ data`: the probability that the value of the test theorem occurs in the
  data.
* `expLogLoss P π μ φ T data L`: the expected log-loss of the learner.

Theorems:

* `logloss_conditional_ge`: the expected log-loss is at least the mean over the data of the
  weighted entropy of `T` on the theorems whose value does not occur.
* `logloss_entropy_ge`: this mean is at least `H(T) - h(ρ) - ρ log |A|`, where `ρ` is the
  recurrence probability and `h` is the binary entropy.
* `logloss_ge`: the two bounds combined.
* `logloss_iid_ge`: the combined bound for `N` independent training theorems with the distribution
  of the test theorem.
* `logloss_no_recurrence_ge`: if the value of the test theorem never occurs in the data, the
  expected log-loss is at least `H(T)`.
-/

open MeasureTheory
open scoped ENNReal

namespace LeanStatProve.Hier

/-! ### Definitions -/

section Defs

variable {X A R Y Ω Ξ : Type*}

@[blueprint "def:elogloss"
  (statement := /-- The \emph{log-loss} of a prediction that gives probability $q$ to the correct
    answer, with values in $[0,\infty]$: $\ell(q)=-\log q$ if $q>0$, and $\ell(0)=\infty$. -/)]
noncomputable def eLogLoss (q : ℝ) : ℝ≥0∞ :=
  if 0 < q then ENNReal.ofReal (-Real.log q) else ⊤

@[blueprint "def:law-equivariant"
  (statement := /-- Let $L_\omega(D,z)\in\mathbb R^{\mathcal A}$ be a randomized learner that
    answers a query $z$ with a vector indexed by the finite set $\mathcal A$. It is
    \emph{permutation-equivariant in distribution} if $L_\omega(D,z)$ is a random variable for all
    $D$ and $z$, and $L_\omega(\sigma D,\sigma z)$ and $L_\omega(D,z)$ have the same distribution
    for every permutation $\sigma$ of the values of the representation, where $\sigma$ acts on the
    first components of $D$. -/)]
structure IsLawEquivariant [MeasurableSpace Ω] (P : Measure Ω)
    (L : Ω → Multiset (R × Y) → R → A → ℝ) : Prop where
  /-- The answer to a query is a random variable. -/
  meas : ∀ D z, Measurable fun ω => L ω D z
  /-- Renaming the values does not change the distribution of the answer. -/
  equivariant : ∀ (σ : Equiv.Perm R) (D : Multiset (R × Y)) (z : R),
    P.map (fun ω => L ω (D.map (Prod.map σ id)) (σ z)) = P.map (fun ω => L ω D z)

@[blueprint "def:occurs"
  (statement := /-- A value $z$ \emph{occurs} in the data $D$ if $D$ contains a pair whose first
    component is $z$. -/)]
def Occurs (D : Multiset (R × Y)) (z : R) : Prop :=
  ∃ p ∈ D, p.1 = z

@[blueprint "def:weighted-entropy"
  (statement := /-- The \emph{weighted entropy} of a weight vector $w\ge0$ on a finite set with
    total mass $u=\sum_a w(a)$ is
    \[
      \sum_a w(a)\log\frac1{w(a)}-u\log\frac1u=u\,H(w/u),
    \]
    where $H(w/u)$ is the Shannon entropy of the normalized vector; it is $0$ for $u=0$. -/)]
noncomputable def weightedEntropy [Fintype A] (w : A → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (w a) - Real.negMulLog (∑ a, w a)

@[blueprint "def:recurrence-prob"
  (statement := /-- Let the data $D=D(\xi)$ be random, where $\xi$ has an arbitrary distribution
    $\pi$ on a finite set, independent of the test theorem $x$ with distribution $\mu$. The
    \emph{recurrence probability} $\rho$ is the probability that the value $\varphi(x)$ of the
    test theorem occurs in $D$. -/)]
noncomputable def recurrenceProb [Fintype Ξ] [Fintype X] (π : Ξ → ℝ) (μ : X → ℝ) (φ : X → R)
    (data : Ξ → Multiset (R × Y)) : ℝ :=
  wprob (prodWeight π μ) fun p : Ξ × X => Occurs (data p.1) (φ p.2)

@[blueprint "def:exp-logloss"
  (statement := /-- The \emph{expected log-loss} of a randomized learner $L$ that predicts $T(x)$
    from $\varphi(x)$ and the random data $D=D(\xi)$:
    \[
      \mathbb E\,\ell\bigl(L_\omega(D,\varphi(x))(T(x))\bigr),
    \]
    where $\xi$ has an arbitrary distribution $\pi$ on a finite set, the test theorem $x$ has
    distribution $\mu$, and $\xi$, $x$ and the randomness $\omega$ of the learner are independent.
    Its values are in $[0,\infty]$. -/)]
noncomputable def expLogLoss [Fintype Ξ] [Fintype X] [MeasurableSpace Ω] (P : Measure Ω)
    (π : Ξ → ℝ) (μ : X → ℝ) (φ : X → R) (T : X → A) (data : Ξ → Multiset (R × Y))
    (L : Ω → Multiset (R × Y) → R → A → ℝ) : ℝ≥0∞ :=
  ∑ ξ, ENNReal.ofReal (π ξ) *
    ∑ x, ENNReal.ofReal (μ x) * ∫⁻ ω, eLogLoss (L ω (data ξ) (φ x) (T x)) ∂P

end Defs

/-! ### The weighted entropy -/

section Entropy

variable {X A : Type*} [Fintype X] [Fintype A]

/-- The weighted entropy is the mass times the entropy of the normalized vector. -/
@[blueprint "lem:weighted-entropy-eq"
  (statement := /-- If $u=\sum_a w(a)\ne0$, the weighted entropy of $w$ is $u\,H(w/u)$. -/)]
theorem weightedEntropy_eq_mul_entFin (w : A → ℝ) (hu : ∑ a, w a ≠ 0) :
    weightedEntropy w = (∑ a, w a) * entFin fun a => w a / ∑ b, w b := by
  set u := ∑ a, w a with hu'
  have h : ∀ a, Real.negMulLog (w a) =
      w a * Real.negMulLog u / u + u * -(w a / u * Real.log (w a / u)) := by
    intro a
    have h1 : w a = u * (w a / u) := by field_simp
    conv_lhs => rw [h1, Real.negMulLog_mul]
    simp only [Real.negMulLog]
    ring
  unfold weightedEntropy entFin
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, ← hu', ← Finset.mul_sum, Finset.sum_neg_distrib, mul_div_assoc,
    mul_div_cancel₀ _ hu]
  ring

/-- For a probability vector the weighted entropy is the Shannon entropy. -/
@[blueprint "lem:weighted-entropy-pmf"
  (statement := /-- If $\sum_a w(a)=1$, the weighted entropy of $w$ is
    $\sum_a w(a)\log\frac1{w(a)}$. -/)]
theorem weightedEntropy_of_sum_eq_one {w : A → ℝ} (hw : ∑ a, w a = 1) :
    weightedEntropy w = ∑ a, Real.negMulLog (w a) := by
  rw [weightedEntropy, hw, Real.negMulLog_one, sub_zero]

/-- **Gibbs' inequality** for a weight vector. -/
@[blueprint "lem:weighted-gibbs"
  (statement := /-- \emph{Gibbs' inequality.} Let $w\ge0$, let $q$ be a probability vector, and
    let $q(a)>0$ whenever $w(a)>0$. Then the weighted entropy of $w$ is at most
    $\sum_a w(a)\log\frac1{q(a)}$. -/)]
theorem weightedEntropy_le_cross {w q : A → ℝ} (hw : ∀ a, 0 ≤ w a) (hq : IsPMF q)
    (hac : ∀ a, 0 < w a → 0 < q a) :
    weightedEntropy w ≤ ∑ a, w a * -Real.log (q a) := by
  set u := ∑ a, w a with hu
  /-- Step 1. Termwise, $w\log\frac1w+w\log u+w\log q=w\log\frac{uq}{w}\le uq-w$, because
  $\log t\le t-1$. -/
  have h : ∀ a, Real.negMulLog (w a) ≤
      w a * -Real.log (q a) + (u * q a - w a) - w a * Real.log u := by
    intro a
    have hu0 : 0 ≤ u := Finset.sum_nonneg fun a _ => hw a
    rcases (hw a).eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using mul_nonneg hu0 (hq.nonneg a)
    · have hqa := hac a h0
      have hupos : 0 < u := h0.trans_le
        (Finset.single_le_sum (f := w) (fun b _ => hw b) (Finset.mem_univ a))
      have h1 := Real.log_le_sub_one_of_pos (x := u * q a / w a) (by positivity)
      rw [Real.log_div (by positivity) h0.ne', Real.log_mul hupos.ne' hqa.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h0.le
      have h3 : w a * (u * q a / w a - 1) = u * q a - w a := by field_simp
      rw [h3] at h2
      simp only [Real.negMulLog]
      linarith
  /-- Step 2. Sum over $a$; the terms $uq(a)-w(a)$ sum to $u-u=0$. -/
  have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h a
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hq.sum_eq_one, ← Finset.sum_mul, ← hu] at h2
  unfold weightedEntropy
  rw [← hu]
  simp only [Real.negMulLog] at h2 ⊢
  linarith

/-- The weighted entropy is nonnegative. -/
@[blueprint "lem:weighted-entropy-nonneg"
  (statement := /-- The weighted entropy of a vector $w\ge0$ is nonnegative. -/)]
theorem weightedEntropy_nonneg {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) : 0 ≤ weightedEntropy w := by
  /-- Each $w(a)$ is at most $u=\sum_a w(a)$, so $w(a)\log\frac1{w(a)}\ge w(a)\log\frac1u$. -/
  have h : ∀ a, w a * -Real.log (∑ b, w b) ≤ Real.negMulLog (w a) := by
    intro a
    rcases (hw a).eq_or_lt with h0 | h0
    · simp [← h0]
    · have h1 := Real.log_le_log h0
        (Finset.single_le_sum (f := w) (fun b _ => hw b) (Finset.mem_univ a))
      have h2 := mul_le_mul_of_nonneg_left h1 h0.le
      simp only [Real.negMulLog]
      linarith
  have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h a
  rw [← Finset.sum_mul] at h2
  unfold weightedEntropy
  simp only [Real.negMulLog] at h2 ⊢
  linarith

/-- The weighted entropy is at most the mass times `log |A|`. -/
@[blueprint "lem:weighted-entropy-le-card"
  (statement := /-- The weighted entropy of a vector $w\ge0$ on a finite nonempty set
    $\mathcal A$ is at most $\bigl(\sum_a w(a)\bigr)\log|\mathcal A|$. -/)]
theorem weightedEntropy_le_mul_log_card [Nonempty A] {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    weightedEntropy w ≤ (∑ a, w a) * Real.log (Fintype.card A) := by
  /-- Gibbs' inequality for the uniform probability vector. -/
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  refine (weightedEntropy_le_cross hw (isPMF_uniformWeight (J := A)) fun a _ => ?_).trans_eq ?_
  · unfold uniformWeight
    positivity
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold uniformWeight
    rw [one_div, Real.log_inv, neg_neg]

/-- The function `x log (1 / x)` is subadditive. -/
@[blueprint "lem:neg-mul-log-add-le"
  (statement := /-- For $x,y\ge0$,
    $(x+y)\log\frac1{x+y}\le x\log\frac1x+y\log\frac1y$. -/)]
theorem negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x + y) ≤ Real.negMulLog x + Real.negMulLog y := by
  /-- The logarithm is monotone: $x\log x\le x\log(x+y)$ and $y\log y\le y\log(x+y)$. -/
  have h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → s * Real.log s ≤ s * Real.log t := by
    intro s t hs hst
    rcases hs.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 hst) hs
  have h1 := h x (x + y) hx (by linarith)
  have h2 := h y (x + y) hy (by linarith)
  simp only [Real.negMulLog]
  linarith

/-- The probabilities of the values of `T` on an event sum to the probability of the event. -/
@[blueprint "lem:wprob-sum-fibers"
  (statement := /-- For $T:\mathcal X\to\mathcal A$ and an event $q$,
    $\sum_a\mathbb P(T=a,\ q)=\mathbb P(q)$. -/)]
theorem sum_wprob_fiber (μ : X → ℝ) (T : X → A) (q : X → Prop) :
    ∑ a, wprob μ (fun x => T x = a ∧ q x) = wprob μ q := by
  classical
  simp only [wprob_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : q x <;> simp [h]

/-- The entropy of `T` is split by an event `q`. -/
@[blueprint "lem:entropy-split"
  (statement := /-- Let $x$ have distribution $\mu$, let $T(x)\in\mathcal A$, and let $q$ be an
    event of probability $r$. Then
    \[
      H(T)\le W+h(r)+r\log|\mathcal A|,
    \]
    where $W$ is the weighted entropy of $a\mapsto\mathbb P(T=a,\ \neg q)$ and $h$ is the binary
    entropy. -/)]
theorem entropy_le_weightedEntropy_add {μ : X → ℝ} (hμ : IsPMF μ) (T : X → A) (q : X → Prop) :
    ∑ a, Real.negMulLog (wprob μ fun x => T x = a) ≤
      weightedEntropy (fun a => wprob μ fun x => T x = a ∧ ¬ q x) +
        Real.binEntropy (wprob μ q) + wprob μ q * Real.log (Fintype.card A) := by
  classical
  have : Nonempty A := hμ.nonempty_type.map T
  set w : A → ℝ := fun a => wprob μ fun x => T x = a ∧ ¬ q x with hw
  set v : A → ℝ := fun a => wprob μ fun x => T x = a ∧ q x with hv
  have hw0 : ∀ a, 0 ≤ w a := fun a => wprob_nonneg hμ.nonneg _
  have hv0 : ∀ a, 0 ≤ v a := fun a => wprob_nonneg hμ.nonneg _
  have hsw : ∑ a, w a = 1 - wprob μ q := by
    rw [hw, sum_wprob_fiber μ T fun x => ¬ q x, wprob_not, hμ.sum_eq_one]
  have hsv : ∑ a, v a = wprob μ q := sum_wprob_fiber μ T q
  /-- Step 1. $\mathbb P(T=a)=w(a)+v(a)$ with $w(a)=\mathbb P(T=a,\neg q)$ and
  $v(a)=\mathbb P(T=a,q)$. -/
  have hsplit : ∀ a, wprob μ (fun x => T x = a) = w a + v a := by
    intro a
    simp only [hw, hv, wprob_eq_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : T x = a <;> by_cases h' : q x <;> simp [h, h']
  /-- Step 2. By subadditivity $H(T)$ is at most the sum of the two unnormalized entropies. -/
  have h1 : ∑ a, Real.negMulLog (wprob μ fun x => T x = a) ≤
      ∑ a, Real.negMulLog (w a) + ∑ a, Real.negMulLog (v a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hsplit a]
    exact negMulLog_add_le (hw0 a) (hv0 a)
  /-- Step 3. The entropy of $v$ is at most that of a uniform vector of the same mass $r$. -/
  have h2 := weightedEntropy_le_mul_log_card hv0
  unfold weightedEntropy at h2 ⊢
  rw [hsv] at h2
  rw [hsw, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith

end Entropy

/-! ### The log-loss -/

section Learner

variable {X A R Y Ω : Type*} [Fintype X] [Fintype A] [MeasurableSpace Ω] {P : Measure Ω}

/-- The log-loss is a measurable function of the probability. -/
@[blueprint "lem:elogloss-measurable"
  (statement := /-- The log-loss $\ell:\mathbb R\to[0,\infty]$ is measurable. -/)]
theorem measurable_eLogLoss : Measurable eLogLoss :=
  Measurable.ite measurableSet_Ioi Real.measurable_log.neg.ennreal_ofReal measurable_const

/-- Gibbs' inequality for the log-loss with values in `ℝ≥0∞`. -/
@[blueprint "lem:elogloss-gibbs"
  (statement := /-- For $w\ge0$ and every probability vector $q$, the weighted entropy of $w$ is
    at most $\sum_a w(a)\,\ell(q(a))$. -/)]
theorem weightedEntropy_le_sum_eLogLoss {w q : A → ℝ} (hw : ∀ a, 0 ≤ w a) (hq : IsPMF q) :
    ENNReal.ofReal (weightedEntropy w) ≤ ∑ a, ENNReal.ofReal (w a) * eLogLoss (q a) := by
  by_cases hac : ∀ a, 0 < w a → 0 < q a
  · /-- If $q(a)>0$ whenever $w(a)>0$, all terms are finite and this is Gibbs' inequality. -/
    have hq1 : ∀ a, q a ≤ 1 := fun a => hq.sum_eq_one ▸
      Finset.single_le_sum (f := q) (fun b _ => hq.nonneg b) (Finset.mem_univ a)
    have hterm : ∀ a, ENNReal.ofReal (w a) * eLogLoss (q a) =
        ENNReal.ofReal (w a * -Real.log (q a)) := by
      intro a
      rcases (hw a).eq_or_lt with h0 | h0
      · simp [← h0]
      · rw [eLogLoss, ite_eq_left (hac a h0), ENNReal.ofReal_mul (hw a)]
    rw [Finset.sum_congr rfl fun a _ => hterm a, ← ENNReal.ofReal_sum_of_nonneg fun a _ =>
      mul_nonneg (hw a) (neg_nonneg.mpr (Real.log_nonpos (hq.nonneg a) (hq1 a)))]
    exact ENNReal.ofReal_le_ofReal (weightedEntropy_le_cross hw hq hac)
  · /-- If $q(a)=0<w(a)$ for some $a$, the right-hand side is infinite. -/
    push Not at hac
    obtain ⟨a, ha, hqa⟩ := hac
    have htop : ENNReal.ofReal (w a) * eLogLoss (q a) = ⊤ := by
      rw [eLogLoss, ite_eq_right (not_lt.mpr hqa)]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'
    have h := Finset.single_le_sum (f := fun a => ENNReal.ofReal (w a) * eLogLoss (q a))
      (fun b _ => zero_le) (Finset.mem_univ a)
    exact le_top.trans (htop.symm.trans_le h)

omit [Fintype A] in
/-- The answer of an equivariant learner has the same distribution at any two values that do not
occur in the data. -/
@[blueprint "lem:law-equivariant-unseen"
  (statement := /-- If $L$ is permutation-equivariant in distribution and neither $z$ nor $z'$
    occurs in $D$, then $L_\omega(D,z)$ and $L_\omega(D,z')$ have the same distribution. -/)]
theorem IsLawEquivariant.map_eq {L : Ω → Multiset (R × Y) → R → A → ℝ}
    (hL : IsLawEquivariant P L) {D : Multiset (R × Y)} {z z' : R} (hz : ¬ Occurs D z)
    (hz' : ¬ Occurs D z') : P.map (fun ω => L ω D z) = P.map (fun ω => L ω D z') := by
  classical
  /-- The transposition of $z$ and $z'$ does not change the data. -/
  have hD : D.map (Prod.map (Equiv.swap z z') id) = D := by
    conv_rhs => rw [← Multiset.map_id D]
    refine Multiset.map_congr rfl fun p hp => ?_
    exact Prod.ext (Equiv.swap_apply_of_ne_of_ne (fun h => hz ⟨p, hp, h⟩)
      fun h => hz' ⟨p, hp, h⟩) rfl
  have h := hL.equivariant (Equiv.swap z z') D z
  rw [hD, Equiv.swap_apply_left] at h
  exact h.symm

omit [Fintype A] in
/-- The expected log-loss of an equivariant learner is the same at any two values that do not
occur in the data. -/
@[blueprint "lem:law-equivariant-lintegral"
  (statement := /-- If $L$ is permutation-equivariant in distribution and neither $z$ nor $z'$
    occurs in $D$, then
    $\mathbb E\,\ell(L_\omega(D,z)(a))=\mathbb E\,\ell(L_\omega(D,z')(a))$ for all $a$. -/)]
theorem IsLawEquivariant.lintegral_eLogLoss_eq {L : Ω → Multiset (R × Y) → R → A → ℝ}
    (hL : IsLawEquivariant P L) {D : Multiset (R × Y)} {z z' : R} (hz : ¬ Occurs D z)
    (hz' : ¬ Occurs D z') (a : A) :
    ∫⁻ ω, eLogLoss (L ω D z a) ∂P = ∫⁻ ω, eLogLoss (L ω D z' a) ∂P := by
  have hm : Measurable fun f : A → ℝ => eLogLoss (f a) :=
    measurable_eLogLoss.comp (measurable_pi_apply a)
  rw [← lintegral_map hm (hL.meas D z), ← lintegral_map hm (hL.meas D z'), hL.map_eq hz hz']

/-- The bound for fixed data. -/
@[blueprint "lem:logloss-fixed-data"
  (statement := /-- For fixed data $D$, the expected log-loss on a test theorem $x$ with
    distribution $\mu$ is at least the weighted entropy of
    $a\mapsto\mathbb P(T(x)=a,\ \varphi(x)\text{ does not occur in }D)$. -/)]
theorem logloss_fixed_data_ge [IsProbabilityMeasure P] {μ : X → ℝ} (hμ : IsPMF μ) (φ : X → R)
    (T : X → A) {L : Ω → Multiset (R × Y) → R → A → ℝ} (hL : IsLawEquivariant P L)
    (hpmf : ∀ ω D z, IsPMF (L ω D z)) (D : Multiset (R × Y)) :
    ENNReal.ofReal (weightedEntropy fun a => wprob μ fun x => T x = a ∧ ¬ Occurs D (φ x)) ≤
      ∑ x, ENNReal.ofReal (μ x) * ∫⁻ ω, eLogLoss (L ω D (φ x) (T x)) ∂P := by
  classical
  by_cases hall : ∀ x, Occurs D (φ x)
  · /-- Step 1. If every value occurs, the weight vector is zero and so is the bound. -/
    have h0 : (fun a => wprob μ fun x => T x = a ∧ ¬ Occurs D (φ x)) = fun _ => 0 := by
      funext a
      rw [wprob_eq_sum]
      exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => h.2 (hall x)
    rw [h0]
    simp [weightedEntropy]
  /-- Step 2. Otherwise fix a theorem $x_0$ whose value $z_0$ does not occur. -/
  push Not at hall
  obtain ⟨x₀, hx₀⟩ := hall
  set z₀ := φ x₀ with hz₀
  set w : A → ℝ := fun a => wprob μ fun x => T x = a ∧ ¬ Occurs D (φ x) with hw
  have hw0 : ∀ a, 0 ≤ w a := fun a => wprob_nonneg hμ.nonneg _
  have hm : ∀ a, Measurable fun ω => eLogLoss (L ω D z₀ a) := fun a =>
    measurable_eLogLoss.comp ((measurable_pi_apply a).comp (hL.meas D z₀))
  /-- Step 3. Gibbs' inequality for every value of the randomness of the learner. -/
  have hgibbs : ∫⁻ _, ENNReal.ofReal (weightedEntropy w) ∂P ≤
      ∫⁻ ω, ∑ a, ENNReal.ofReal (w a) * eLogLoss (L ω D z₀ a) ∂P :=
    lintegral_mono fun ω => weightedEntropy_le_sum_eLogLoss hw0 (hpmf ω D z₀)
  calc ENNReal.ofReal (weightedEntropy w)
      = ∫⁻ _, ENNReal.ofReal (weightedEntropy w) ∂P := by simp
    _ ≤ ∫⁻ ω, ∑ a, ENNReal.ofReal (w a) * eLogLoss (L ω D z₀ a) ∂P := hgibbs
    _ = ∑ a, ENNReal.ofReal (w a) * ∫⁻ ω, eLogLoss (L ω D z₀ a) ∂P := by
        rw [lintegral_finsetSum _ fun a _ => (hm a).const_mul _]
        exact Finset.sum_congr rfl fun a _ => lintegral_const_mul _ (hm a)
    _ = ∑ x, ∑ a, ENNReal.ofReal (if T x = a ∧ ¬ Occurs D (φ x) then μ x else 0) *
          ∫⁻ ω, eLogLoss (L ω D z₀ a) ∂P := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hwa : w a = ∑ x, if T x = a ∧ ¬ Occurs D (φ x) then μ x else 0 := wprob_eq_sum _ _
        rw [← Finset.sum_mul, hwa, ENNReal.ofReal_sum_of_nonneg]
        intro x _
        split_ifs
        · exact hμ.nonneg x
        · exact le_rfl
    _ ≤ ∑ x, ENNReal.ofReal (μ x) * ∫⁻ ω, eLogLoss (L ω D (φ x) (T x)) ∂P := by
        /-- Step 4. At a theorem whose value does not occur, the expected log-loss is the one at
        $z_0$; at the other theorems it is nonnegative. -/
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : Occurs D (φ x)
        · simp [hx]
        · rw [Finset.sum_eq_single (T x) (fun a _ ha => by simp [ha.symm])
            fun h => absurd (Finset.mem_univ _) h, ite_eq_left ⟨rfl, hx⟩,
            hL.lintegral_eLogLoss_eq hx₀ hx]

end Learner

/-! ### The recurrence probability -/

section Main

variable {X A R Y Ω Ξ : Type*} [Fintype X] [Fintype Ξ]

/-- The recurrence probability is the mean of the conditional recurrence probabilities. -/
@[blueprint "lem:recurrence-prob-sum"
  (statement := /-- The recurrence probability is the mean over the data $D$ of the probability
    that the value of the test theorem occurs in $D$. -/)]
theorem recurrenceProb_eq_sum (π : Ξ → ℝ) (μ : X → ℝ) (φ : X → R)
    (data : Ξ → Multiset (R × Y)) :
    recurrenceProb π μ φ data = ∑ ξ, π ξ * wprob μ fun x => Occurs (data ξ) (φ x) :=
  wprob_prodWeight_fst _ _ _

/-- The i.i.d. product weight of a probability vector is a probability vector. -/
@[blueprint "lem:pi-weight-pmf"
  (statement := /-- If $\mu$ is a probability vector on a finite set $\mathcal X$, then
    $(x_1,\dots,x_N)\mapsto\prod_{n}\mu(x_n)$ is a probability vector on $\mathcal X^N$. -/)]
theorem isPMF_piWeight {μ : X → ℝ} (hμ : IsPMF μ) (N : ℕ) :
    IsPMF (piWeight μ : (Fin N → X) → ℝ) := by
  classical
  exact ⟨piWeight_nonneg hμ.nonneg, by rw [sum_piWeight, hμ.sum_eq_one, one_pow]⟩

/-! ### The theorems -/

variable [Fintype A] [MeasurableSpace Ω] {P : Measure Ω}

/-- **The log-loss at unseen values, conditional on the data.** -/
@[blueprint "prop:logloss-conditional"
  (statement := /-- Let the data $D$ be random, with any distribution on a finite set,
    independent of the test theorem $x$ with distribution $\mu$ on a finite set. Let a randomized
    learner, permutation-equivariant in distribution, predict $T(x)\in\mathcal A$ from
    $\varphi(x)$ and $D$ by a probability vector on the finite set $\mathcal A$. Then its expected
    log-loss is at least
    \[
      \mathbb E_D\Bigl[\sum_a w_D(a)\log\frac1{w_D(a)}-u_D\log\frac1{u_D}\Bigr]
        =\mathbb E_D\bigl[u_D\,H(w_D/u_D)\bigr],
    \]
    where $w_D(a)=\mathbb P(T(x)=a,\ \varphi(x)\text{ does not occur in }D\mid D)$ and
    $u_D=\sum_aw_D(a)$ is the conditional probability given $D$ that $\varphi(x)$ does not occur
    in $D$. -/)]
theorem logloss_conditional_ge [IsProbabilityMeasure P] {π : Ξ → ℝ} (hπ : IsPMF π) {μ : X → ℝ}
    (hμ : IsPMF μ) (φ : X → R) (T : X → A) (data : Ξ → Multiset (R × Y))
    {L : Ω → Multiset (R × Y) → R → A → ℝ} (hL : IsLawEquivariant P L)
    (hpmf : ∀ ω D z, IsPMF (L ω D z)) :
    ENNReal.ofReal (∑ ξ, π ξ *
        weightedEntropy fun a => wprob μ fun x => T x = a ∧ ¬ Occurs (data ξ) (φ x)) ≤
      expLogLoss P π μ φ T data L := by
  /-- Average the bound for fixed data over the data. -/
  rw [ENNReal.ofReal_sum_of_nonneg fun ξ _ => mul_nonneg (hπ.nonneg ξ)
    (weightedEntropy_nonneg fun a => wprob_nonneg hμ.nonneg _)]
  unfold expLogLoss
  refine Finset.sum_le_sum fun ξ _ => ?_
  rw [ENNReal.ofReal_mul (hπ.nonneg ξ)]
  gcongr
  exact logloss_fixed_data_ge hμ φ T hL hpmf (data ξ)

/-- **The entropy at unseen values and the recurrence probability.** -/
@[blueprint "prop:logloss-entropy"
  (statement := /-- Let the data $D$ be random, with any distribution on a finite set, independent
    of the test theorem $x$ with distribution $\mu$. In the notation of the conditional bound, let
    $\rho$ be the probability that $\varphi(x)$ occurs in $D$, and let $H(T)$ be the entropy of
    $T(x)$. Then
    \[
      \mathbb E_D\bigl[u_D\,H(w_D/u_D)\bigr]\ge H(T)-h(\rho)-\rho\log|\mathcal A|,
    \]
    where $h(\rho)=\rho\log\frac1\rho+(1-\rho)\log\frac1{1-\rho}$ is the binary entropy. -/)]
theorem logloss_entropy_ge {π : Ξ → ℝ} (hπ : IsPMF π) {μ : X → ℝ} (hμ : IsPMF μ) (φ : X → R)
    (T : X → A) (data : Ξ → Multiset (R × Y)) :
    ∑ a, Real.negMulLog (wprob μ fun x => T x = a) -
        Real.binEntropy (recurrenceProb π μ φ data) -
        recurrenceProb π μ φ data * Real.log (Fintype.card A) ≤
      ∑ ξ, π ξ *
        weightedEntropy fun a => wprob μ fun x => T x = a ∧ ¬ Occurs (data ξ) (φ x) := by
  set r : Ξ → ℝ := fun ξ => wprob μ fun x => Occurs (data ξ) (φ x) with hr
  have hρ : recurrenceProb π μ φ data = ∑ ξ, π ξ * r ξ := recurrenceProb_eq_sum π μ φ data
  /-- Step 1. For fixed data split the entropy of $T$ by the event that the value of the test
  theorem occurs in the data, and average over the data. -/
  have h1 := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left
      (entropy_le_weightedEntropy_add hμ T fun x => Occurs (data ξ) (φ x)) (hπ.nonneg ξ)
  rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul] at h1
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc] at h1
  rw [← Finset.sum_mul, ← hρ] at h1
  /-- Step 2. The binary entropy is concave (Jensen's inequality). -/
  have h2 : ∑ ξ, π ξ * Real.binEntropy (r ξ) ≤ Real.binEntropy (recurrenceProb π μ φ data) := by
    rw [hρ]
    exact Real.strictConcave_binEntropy.concaveOn.le_map_sum (fun ξ _ => hπ.nonneg ξ)
      hπ.sum_eq_one fun ξ _ =>
        ⟨wprob_nonneg hμ.nonneg _, wprob_le_one hμ.nonneg hμ.sum_eq_one.le _⟩
  linarith

/-- **The log-loss of an equivariant learner and the recurrence probability.** -/
@[blueprint "prop:logloss"
  (statement := /-- Let the data $D$ be random, with any distribution on a finite set, independent
    of the test theorem $x$ with distribution $\mu$ on a finite set, and let $\rho$ be the
    probability that $\varphi(x)$ occurs in $D$. A randomized learner, permutation-equivariant in
    distribution, that predicts $T(x)\in\mathcal A$ from $\varphi(x)$ and $D$ by a probability
    vector on the finite set $\mathcal A$ has expected log-loss at least
    \[
      H(T)-h(\rho)-\rho\log|\mathcal A|,
    \]
    where $H(T)$ is the entropy of $T(x)$ and $h$ is the binary entropy. -/)]
theorem logloss_ge [IsProbabilityMeasure P] {π : Ξ → ℝ} (hπ : IsPMF π) {μ : X → ℝ}
    (hμ : IsPMF μ) (φ : X → R) (T : X → A) (data : Ξ → Multiset (R × Y))
    {L : Ω → Multiset (R × Y) → R → A → ℝ} (hL : IsLawEquivariant P L)
    (hpmf : ∀ ω D z, IsPMF (L ω D z)) :
    ENNReal.ofReal (∑ a, Real.negMulLog (wprob μ fun x => T x = a) -
        Real.binEntropy (recurrenceProb π μ φ data) -
        recurrenceProb π μ φ data * Real.log (Fintype.card A)) ≤
      expLogLoss P π μ φ T data L :=
  (ENNReal.ofReal_le_ofReal (logloss_entropy_ge hπ hμ φ T data)).trans
    (logloss_conditional_ge hπ hμ φ T data hL hpmf)

/-- **Independent training theorems with the distribution of the test theorem.** -/
@[blueprint "cor:logloss-iid"
  (statement := /-- Let the $N$ training theorems and the test theorem $x$ be independent with
    distribution $\mu$ on a finite set, let the data be any function of the training theorems, and
    let $\rho$ be the probability that $\varphi(x)$ occurs in the data. Then a randomized learner,
    permutation-equivariant in distribution, has expected log-loss at least
    $H(T)-h(\rho)-\rho\log|\mathcal A|$. -/)]
theorem logloss_iid_ge [IsProbabilityMeasure P] {μ : X → ℝ} (hμ : IsPMF μ) {N : ℕ}
    (φ : X → R) (T : X → A) (data : (Fin N → X) → Multiset (R × Y))
    {L : Ω → Multiset (R × Y) → R → A → ℝ} (hL : IsLawEquivariant P L)
    (hpmf : ∀ ω D z, IsPMF (L ω D z)) :
    ENNReal.ofReal (∑ a, Real.negMulLog (wprob μ fun x => T x = a) -
        Real.binEntropy (recurrenceProb (piWeight μ) μ φ data) -
        recurrenceProb (piWeight μ) μ φ data * Real.log (Fintype.card A)) ≤
      expLogLoss P (piWeight μ) μ φ T data L :=
  logloss_ge (isPMF_piWeight hμ N) hμ φ T data hL hpmf

/-- **Without recurrence the log-loss is at least the entropy.** -/
@[blueprint "cor:logloss-no-recurrence"
  (statement := /-- Let the data $D$ be random, with any distribution on a finite set, independent
    of the test theorem $x$ with distribution $\mu$. If $\varphi(x)$ does not occur in $D$ for all
    $D$ and $x$ of positive probability, then the expected log-loss of a randomized learner,
    permutation-equivariant in distribution, is at least $H(T)$. -/)]
theorem logloss_no_recurrence_ge [IsProbabilityMeasure P] {π : Ξ → ℝ} (hπ : IsPMF π)
    {μ : X → ℝ} (hμ : IsPMF μ) (φ : X → R) (T : X → A) (data : Ξ → Multiset (R × Y))
    {L : Ω → Multiset (R × Y) → R → A → ℝ} (hL : IsLawEquivariant P L)
    (hpmf : ∀ ω D z, IsPMF (L ω D z))
    (hno : ∀ ξ x, 0 < π ξ → 0 < μ x → ¬ Occurs (data ξ) (φ x)) :
    ENNReal.ofReal (∑ a, Real.negMulLog (wprob μ fun x => T x = a)) ≤
      expLogLoss P π μ φ T data L := by
  classical
  /-- The recurrence probability is $0$. -/
  have hρ : recurrenceProb π μ φ data = 0 := by
    rw [recurrenceProb_eq_sum]
    refine Finset.sum_eq_zero fun ξ _ => ?_
    rcases (hπ.nonneg ξ).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · rw [wprob_eq_sum, Finset.sum_eq_zero, mul_zero]
      intro x _
      rcases (hμ.nonneg x).eq_or_lt with h1 | h1
      · rw [← h1, ite_self]
      · exact ite_eq_right (hno ξ x h0 h1)
  have h := logloss_ge hπ hμ φ T data hL hpmf
  rwa [hρ, Real.binEntropy_zero, zero_mul, sub_zero, sub_zero] at h

end Main

end LeanStatProve.Hier
