import LeanStatProve.Hier.LearningCover
import FoML.Generalization.Dudley

/-!
# Chaining: the learning rate `N ^ (-1 / d)` of ERM under polynomial entropy

`LeanStatProve.Hier.LearningCover` proves a single-scale learning rate for a class of losses
with a finite sup-norm cover (Hoeffding and a union bound at one scale), which gives the
exponent `-1 / (d + 2)` for a class of metric entropy `(A / x) ^ d`. This file proves the rate
`N ^ (-1 / d)` of the paper for `d > 2` by chaining: Dudley's entropy integral for the
empirical Rademacher complexity and the symmetrization / McDiarmid tail bound, both taken
from the library FoML (`FoML.Generalization.Dudley`).

* `integral_div_rpow_le`: the entropy integral
  `∫ x in a..u, (A / x) ^ (d / 2) ≤ 2 / (d - 2) * A ^ (d / 2) * a ^ (1 - d / 2)`.
* `dudleyEntropyEstimate_le_of_polynomial_entropy`: FoML's Dudley estimate of a class whose
  empirical covering numbers satisfy `log N(x) ≤ (A' / x) ^ d`.
* `uniform_deviation_tail_bound_of_polynomial_entropy`: the resulting tail bound of the
  uniform deviation, in the format of FoML (separable index space), at the scale
  `A' * n ^ (-1 / d)`.
* `exists_internal_cover`, `empiricalFunctionSpace_totallyBounded_of_supCover`,
  `log_coveringNumber_le_of_supCover`, `exists_seq_supDense`: the reduction from improper
  sup-norm covers (the centers are arbitrary functions) to FoML's covering numbers (open
  balls of the empirical L2 pseudometric with centers in the class), with `A' = 2 * A`, and
  a countable sup-norm dense subfamily.
* `uniform_deviation_chaining`, `erm_excess_risk_le_chaining`: the self-contained statements,
  in the format of `erm_excess_risk_le_cover`: no topology on the hypothesis class, the bad
  events are sets of samples defined by an existential quantifier over the hypotheses, and
  their (outer) measure is at most `α`.
* `erm_excess_risk_le_lipschitz_chaining`: the corollary for losses that are Lipschitz
  functions of a represented state, under a hypothesis on the sizes of the nets of the state
  space (the grid cover of `exists_lipschitz_cover` has a logarithmic factor, so this gives
  the rate `N ^ (-1 / d)` for every `d` larger than the dimension of the state space).

The hypothesis class of the main theorems is an arbitrary type. FoML's tail bound needs a
separable index space on which the losses depend continuously; it is applied to a sequence
of hypotheses whose losses are dense in the class for the sup norm (indexed by `ℕ` with the
discrete topology), and the bound is transferred to the whole class by uniform
approximation.
-/

open MeasureTheory ProbabilityTheory Set

namespace LeanStatProve.Hier

/-! ## The entropy integral and Dudley's estimate under polynomial entropy -/

section Entropy

@[blueprint "lem:entropy-integral"
  (statement := /-- \emph{Entropy integral.} Let $d>2$, $A>0$ and $0<a\le u$. Then
    \[
      \int_a^u\Bigl(\frac Ax\Bigr)^{d/2}\,dx\le\frac{2}{d-2}\,A^{d/2}\,a^{1-d/2} .
    \] -/)]
theorem integral_div_rpow_le {A d a u : ℝ} (hA : 0 < A) (hd : 2 < d) (ha : 0 < a)
    (hau : a ≤ u) :
    ∫ x in a..u, (A / x) ^ (d / 2) ≤ 2 / (d - 2) * A ^ (d / 2) * a ^ (1 - d / 2) := by
  have h0 : (0 : ℝ) ∉ uIcc a u := by
    rw [uIcc_of_le hau]
    exact fun h => absurd h.1 (not_le.2 ha)
  /-- Step 1. For $x\in[a,u]$ we have $x>0$ and $(A/x)^{d/2}=A^{d/2}x^{-d/2}$; as
  $-d/2\ne-1$ and $0\notin[a,u]$,
  $\int_a^u x^{-d/2}\,dx=\bigl(u^{1-d/2}-a^{1-d/2}\bigr)/(1-d/2)$. -/
  have hcongr : ∫ x in a..u, (A / x) ^ (d / 2) = ∫ x in a..u, A ^ (d / 2) * x ^ (-(d / 2)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hau] at hx
    have hx0 : 0 < x := ha.trans_le hx.1
    change (A / x) ^ (d / 2) = A ^ (d / 2) * x ^ (-(d / 2))
    rw [Real.div_rpow hA.le hx0.le, Real.rpow_neg hx0.le, div_eq_mul_inv]
  have hr : -(d / 2) ≠ -1 := fun h => by linarith
  have he : -(d / 2) + 1 = 1 - d / 2 := by ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hr, h0⟩), he]
  /-- Step 2. Since $1-d/2<0$ and $u^{1-d/2}\ge 0$,
  $\bigl(u^{1-d/2}-a^{1-d/2}\bigr)/(1-d/2)\le a^{1-d/2}/(d/2-1)=\frac{2}{d-2}a^{1-d/2}$. -/
  have hupos : 0 ≤ u ^ (1 - d / 2) := Real.rpow_nonneg (ha.trans_le hau).le _
  have hAp : 0 ≤ A ^ (d / 2) := Real.rpow_nonneg hA.le _
  have hneg : 1 - d / 2 < 0 := by linarith
  have hd2 : d - 2 ≠ 0 := by
    intro h
    linarith
  have hle : (u ^ (1 - d / 2) - a ^ (1 - d / 2)) / (1 - d / 2)
      ≤ 2 / (d - 2) * a ^ (1 - d / 2) := by
    rw [div_le_iff_of_neg hneg]
    have h2 : 2 / (d - 2) * a ^ (1 - d / 2) * (1 - d / 2) = -a ^ (1 - d / 2) := by
      field_simp
      ring
    rw [h2]
    linarith
  calc A ^ (d / 2) * ((u ^ (1 - d / 2) - a ^ (1 - d / 2)) / (1 - d / 2))
      ≤ A ^ (d / 2) * (2 / (d - 2) * a ^ (1 - d / 2)) := mul_le_mul_of_nonneg_left hle hAp
    _ = 2 / (d - 2) * A ^ (d / 2) * a ^ (1 - d / 2) := by ring

@[blueprint "lem:dudley-polynomial-entropy"
  (statement := /-- \emph{Dudley's estimate under polynomial entropy.} Let
    $F=(f_i)_{i\in I}$ be a nonempty family of real functions on a set $\mathcal X$ and
    $S=(z_1,\dots,z_n)$ a sample such that $F$ is totally bounded for the empirical
    pseudometric $\|f-g\|_S$, $\|f\|_S^2:=\frac1n\sum_{k=1}^n f(z_k)^2$. Let $N(F,S,x)$ be
    the least number of open $\|\cdot\|_S$-balls of radius $x$ with centers in $F$ that
    cover $F$, and
    \[
      D_\alpha(F,S):=4\alpha+\frac{12}{\sqrt n}\int_\alpha^{c/2}
        \sqrt{\log N(F\cup(-F),S,x)}\,dx
    \]
    Dudley's entropy estimate (\texttt{dudleyEntropyEstimate} of the library FoML). If
    $0<\alpha<c/2$, $A'>0$, $d>2$ and $\log N(F,S,x)\le(A'/x)^d$ for all
    $x\in[\alpha,c/2]$, then
    \[
      D_\alpha(F,S)\le 4\alpha+\frac{12}{\sqrt n}\Bigl(\frac c2\sqrt{\log 2}
        +\frac{2}{d-2}\,(A')^{d/2}\,\alpha^{1-d/2}\Bigr) .
    \] -/)]
theorem dudleyEntropyEstimate_le_of_polynomial_entropy {n : ℕ} {ι : Type*} {𝒳 : Type*}
    [Nonempty ι] {F : ι → 𝒳 → ℝ} {S : Fin n → 𝒳}
    (htb : TotallyBounded (univ : Set (EmpiricalFunctionSpace F S))) {α c A' d : ℝ}
    (hα : 0 < α) (hαc : α < c / 2) (hA' : 0 < A') (hd : 2 < d)
    (hent : ∀ x ∈ Icc α (c / 2), Real.log (coveringNumber htb x) ≤ (A' / x) ^ d) :
    dudleyEntropyEstimate F S htb α c
      ≤ 4 * α + 12 / Real.sqrt n * (c / 2 * Real.sqrt (Real.log 2)
          + 2 / (d - 2) * A' ^ (d / 2) * α ^ (1 - d / 2)) := by
  have hle : α ≤ c / 2 := hαc.le
  /-- Step 1 (pointwise bound). Let $x\in[\alpha,c/2]$. Adjoining the negatives at most
  doubles the covering number, $1\le N(F\cup(-F),S,x)\le 2N(F,S,x)$, so
  $\log N(F\cup(-F),S,x)\le\log 2+(A'/x)^d$ and, by the subadditivity of the square root,
  $\sqrt{\log N(F\cup(-F),S,x)}\le\sqrt{\log 2}+(A'/x)^{d/2}$. -/
  have hpt : ∀ x ∈ Icc α (c / 2),
      Real.sqrt (Real.log (coveringNumber
        (signSymmetrization_totallyBounded (F := F) (S := S) htb) x))
      ≤ Real.sqrt (Real.log 2) + (A' / x) ^ (d / 2) := by
    intro x hx
    have hx0 : 0 < x := hα.trans_le hx.1
    have hN1 : 0 < coveringNumber htb x := coveringNumber_nonzero univ_nonempty htb hx0
    have hNs1 : 0 < coveringNumber
        (signSymmetrization_totallyBounded (F := F) (S := S) htb) x :=
      coveringNumber_nonzero univ_nonempty _ hx0
    have h2N : (coveringNumber (signSymmetrization_totallyBounded (F := F) (S := S) htb) x : ℝ)
        ≤ 2 * (coveringNumber htb x : ℝ) := by
      exact_mod_cast coveringNumber_signSymmetrization_le_two_mul htb hx0
    have hlog : Real.log (coveringNumber
          (signSymmetrization_totallyBounded (F := F) (S := S) htb) x)
        ≤ Real.log 2 + (A' / x) ^ d := by
      calc Real.log (coveringNumber
            (signSymmetrization_totallyBounded (F := F) (S := S) htb) x)
          ≤ Real.log (2 * (coveringNumber htb x : ℝ)) :=
            Real.log_le_log (by exact_mod_cast hNs1) h2N
        _ = Real.log 2 + Real.log (coveringNumber htb x) :=
            Real.log_mul (by norm_num) (by exact_mod_cast hN1.ne')
        _ ≤ Real.log 2 + (A' / x) ^ d := add_le_add le_rfl (hent x hx)
    have hq : 0 ≤ A' / x := (div_pos hA' hx0).le
    have hsq : Real.sqrt ((A' / x) ^ d) = (A' / x) ^ (d / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq]
      congr 1
      ring
    calc Real.sqrt (Real.log (coveringNumber
          (signSymmetrization_totallyBounded (F := F) (S := S) htb) x))
        ≤ Real.sqrt (Real.log 2 + (A' / x) ^ d) := Real.sqrt_le_sqrt hlog
      _ ≤ Real.sqrt (Real.log 2) + Real.sqrt ((A' / x) ^ d) := by
          simp only [Real.sqrt_eq_rpow]
          exact Real.rpow_add_le_add_rpow (Real.log_nonneg (by norm_num))
            (Real.rpow_nonneg hq _) (by norm_num) (by norm_num)
      _ = Real.sqrt (Real.log 2) + (A' / x) ^ (d / 2) := by rw [hsq]
  /-- Step 2 (integrability). On $[\alpha,c/2]$ the integrand
  $x\mapsto\sqrt{\log N(F\cup(-F),S,x)}$ is antitone, and $x\mapsto(A'/x)^{d/2}$ is
  continuous; both are interval integrable. -/
  have hint1 : IntervalIntegrable (fun x => Real.sqrt (Real.log (coveringNumber
      (signSymmetrization_totallyBounded (F := F) (S := S) htb) x))) volume α (c / 2) := by
    refine AntitoneOn.intervalIntegrable ?_
    intro x hx y hy hxy
    rw [uIcc_of_le hle] at hx hy
    have hx0 : 0 < x := hα.trans_le hx.1
    have hy0 : 0 < y := hα.trans_le hy.1
    refine Real.sqrt_le_sqrt (Real.log_le_log ?_ ?_)
    · exact_mod_cast coveringNumber_nonzero univ_nonempty
        (signSymmetrization_totallyBounded (F := F) (S := S) htb) hy0
    · exact_mod_cast coveringNumber_antitone
        (signSymmetrization_totallyBounded (F := F) (S := S) htb) hx0 hy0 hxy
  have hint2 : IntervalIntegrable (fun x : ℝ => (A' / x) ^ (d / 2)) volume α (c / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.rpow_const (continuousOn_const.div continuousOn_id fun x hx => ?_)
      fun x _ => Or.inr (by linarith)
    rw [uIcc_of_le hle] at hx
    exact (hα.trans_le hx.1).ne'
  have hint3 : IntervalIntegrable
      (fun x : ℝ => Real.sqrt (Real.log 2) + (A' / x) ^ (d / 2)) volume α (c / 2) :=
    intervalIntegrable_const.add hint2
  /-- Step 3 (integration). By Step 1 and the lemma on the entropy integral,
  $\int_\alpha^{c/2}\sqrt{\log N(F\cup(-F),S,x)}\,dx
  \le(c/2-\alpha)\sqrt{\log 2}+\int_\alpha^{c/2}(A'/x)^{d/2}\,dx
  \le\frac c2\sqrt{\log 2}+\frac{2}{d-2}(A')^{d/2}\alpha^{1-d/2}$. -/
  have hmono := intervalIntegral.integral_mono_on hle hint1 hint3 hpt
  have hsplit : ∫ x in α..c / 2, (Real.sqrt (Real.log 2) + (A' / x) ^ (d / 2))
      = (c / 2 - α) * Real.sqrt (Real.log 2) + ∫ x in α..c / 2, (A' / x) ^ (d / 2) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hint2,
      intervalIntegral.integral_const, smul_eq_mul]
  have hT1 := integral_div_rpow_le hA' hd hα hle
  have hsqrt2 : 0 ≤ Real.sqrt (Real.log 2) := Real.sqrt_nonneg _
  have hcoef : 0 ≤ 12 / Real.sqrt n := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  unfold dudleyEntropyEstimate
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hcoef)
  calc ∫ x in α..c / 2, Real.sqrt (Real.log (coveringNumber
        (signSymmetrization_totallyBounded (F := F) (S := S) htb) x))
      ≤ ∫ x in α..c / 2, (Real.sqrt (Real.log 2) + (A' / x) ^ (d / 2)) := hmono
    _ = (c / 2 - α) * Real.sqrt (Real.log 2) + ∫ x in α..c / 2, (A' / x) ^ (d / 2) := hsplit
    _ ≤ c / 2 * Real.sqrt (Real.log 2) + 2 / (d - 2) * A' ^ (d / 2) * α ^ (1 - d / 2) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) hsqrt2) hT1

end Entropy

/-! ## The tail bound of the uniform deviation, in the format of FoML -/

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} {𝒳 : Type*} {μ : Measure Ω} {n : ℕ}

@[blueprint "thm:uniform-deviation-chaining"
  (statement := /-- \emph{Uniform deviation under polynomial entropy (chaining).} Let
    $(\Omega,\mu)$ be a probability space, $X:\Omega\to\mathcal X$ measurable, $I$ a
    nonempty separable first-countable topological space and $f_i:\mathcal X\to\mathbb R$
    ($i\in I$) measurable functions with $|f_i|\le b$, $b>0$, such that $i\mapsto f_i(x)$ is
    continuous for every $x$. Let $n\ge 1$, $A'>0$ and $d>2$, and assume that for every
    sample $S\in\mathcal X^n$ the class $F=(f_i)_i$ is totally bounded for the empirical
    pseudometric $\|\cdot\|_S$ and its covering numbers (open balls, centers in $F$) satisfy
    \[
      \log N(F,S,x)\le\Bigl(\frac{A'}{x}\Bigr)^d\qquad(0<x\le b/2).
    \]
    If $(2A'/b)^d<n$, then for every $\delta\in(0,1]$, with probability at least $1-\delta$
    over the i.i.d.\ sample $Z_1,\dots,Z_n\sim\mu$,
    \[
      \sup_{i\in I}\Bigl|\frac1n\sum_{k=1}^n f_i(X(Z_k))-\mathbb E\,f_i(X(Z))\Bigr|
      <\Bigl(8+\frac{48}{d-2}\Bigr)A'\,n^{-1/d}
        +\frac{12\,b\sqrt{\log 2}+3\,b\sqrt{2\log(2/\delta)}}{\sqrt n} .
    \]
    This is Dudley's entropy integral at the scale $\alpha=A'n^{-1/d}$, combined with
    symmetrization and McDiarmid's inequality (the tail bound of the library FoML). -/)]
theorem uniform_deviation_tail_bound_of_polynomial_entropy [MeasurableSpace 𝒳] [Nonempty 𝒳]
    [Nonempty ι] [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι]
    [FirstCountableTopology ι] [IsProbabilityMeasure μ] (f : ι → 𝒳 → ℝ)
    (hf : ∀ h, Measurable (f h)) (X : Ω → 𝒳) (hX : Measurable X) {b : ℝ} (hb : 0 < b)
    (hf_bound : ∀ h x, |f h x| ≤ b) (hf_cont : ∀ x : 𝒳, Continuous fun h => f h x)
    (hn : 0 < n)
    (htb : ∀ S : Fin n → 𝒳, TotallyBounded (univ : Set (EmpiricalFunctionSpace f S)))
    {A' d : ℝ} (hA' : 0 < A') (hd : 2 < d)
    (hent : ∀ (S : Fin n → 𝒳) (x : ℝ), 0 < x → x ≤ b / 2 →
      Real.log (coveringNumber (htb S) x) ≤ (A' / x) ^ d)
    (hlarge : (2 * A' / b) ^ d < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n => μ).real
        {S : Fin n → Ω |
          (8 + 48 / (d - 2)) * A' * (n : ℝ) ^ (-1 / d)
              + (12 * b * Real.sqrt (Real.log 2)
                + 3 * b * Real.sqrt (2 * Real.log (2 / δ))) / Real.sqrt n
            ≤ uniformDeviation n f μ X (X ∘ S)}
      ≤ δ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hd0 : 0 < d := by linarith
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  /-- Step 1 (the scale). Let $\alpha:=A'n^{-1/d}>0$. From $(2A'/b)^d<n$ we get
  $2A'/b<n^{1/d}$, i.e.\ $\alpha<b/2$. -/
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = A' * (n : ℝ) ^ (-1 / d) := ⟨_, rfl⟩
  have hnpow : 0 < (n : ℝ) ^ (-1 / d) := Real.rpow_pos_of_pos hn0 _
  have hα : 0 < α := by
    rw [hαdef]
    exact mul_pos hA' hnpow
  have hroot : 2 * A' / b < (n : ℝ) ^ (1 / d) := by
    have h0 : 0 ≤ 2 * A' / b := by positivity
    have h1 : ((2 * A' / b) ^ d) ^ (1 / d) < (n : ℝ) ^ (1 / d) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg h0 _) hlarge (by positivity)
    rwa [← Real.rpow_mul h0, mul_one_div_cancel hd0.ne', Real.rpow_one] at h1
  have hαb : α < b / 2 := by
    have hinv : (n : ℝ) ^ (-1 / d) = ((n : ℝ) ^ (1 / d))⁻¹ := by
      rw [← Real.rpow_neg hn0.le]
      congr 1
      ring
    rw [div_lt_iff₀' hb] at hroot
    rw [hαdef, hinv, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hn0 _)]
    linarith
  /-- Step 2 (Dudley's estimate). As $|f_i|\le b$, $\|f_i\|_S\le b$ for every sample. By the
  lemma on Dudley's estimate under polynomial entropy with $c=b$, for every sample $S$,
  $D_\alpha(F,S)\le 4\alpha+\frac{12}{\sqrt n}\bigl(\frac b2\sqrt{\log 2}
  +\frac{2}{d-2}(A')^{d/2}\alpha^{1-d/2}\bigr)$. -/
  have hnorm : ∀ (S : Fin n → 𝒳) (h : ι), empiricalNorm S (f h) ≤ b := fun S h =>
    empiricalNorm_le_of_abs_le hn S (f h) hb.le fun k => hf_bound h (S k)
  have hdud : ∀ S : Fin n → 𝒳, dudleyEntropyEstimate f S (htb S) α b
      ≤ 4 * α + 12 / Real.sqrt n * (b / 2 * Real.sqrt (Real.log 2)
          + 2 / (d - 2) * A' ^ (d / 2) * α ^ (1 - d / 2)) := fun S =>
    dudleyEntropyEstimate_le_of_polynomial_entropy (htb S) hα hαb hA' hd fun x hx =>
      hent S x (hα.trans_le hx.1) hx.2
  /-- Step 3 (the choice of the scale balances the two terms).
  $(A')^{d/2}\alpha^{1-d/2}=A'\,n^{-1/d+1/2}$, hence
  $(A')^{d/2}\alpha^{1-d/2}/\sqrt n=A'n^{-1/d}=\alpha$. -/
  have hkey : A' ^ (d / 2) * α ^ (1 - d / 2) / Real.sqrt n = α := by
    have e1 : A' ^ (d / 2) * A' ^ (1 - d / 2) = A' := by
      rw [← Real.rpow_add hA']
      have h1 : d / 2 + (1 - d / 2) = 1 := by ring
      rw [h1, Real.rpow_one]
    have e2 : ((n : ℝ) ^ (-1 / d)) ^ (1 - d / 2) = (n : ℝ) ^ (-1 / d) * Real.sqrt n := by
      rw [← Real.rpow_mul hn0.le, Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
      congr 1
      field_simp
      ring
    rw [hαdef, Real.mul_rpow hA'.le hnpow.le, e2]
    calc A' ^ (d / 2) * (A' ^ (1 - d / 2) * ((n : ℝ) ^ (-1 / d) * Real.sqrt n)) / Real.sqrt n
        = A' ^ (d / 2) * A' ^ (1 - d / 2) * (n : ℝ) ^ (-1 / d)
            * (Real.sqrt n / Real.sqrt n) := by ring
      _ = A' * (n : ℝ) ^ (-1 / d) := by rw [e1, div_self hs, mul_one]
  /-- Step 4 (the threshold). By Steps 2 and 3, for every sample,
  $2D_\alpha(F,S)+3b\sqrt{2\log(2/\delta)/n}
  \le\bigl(8+\frac{48}{d-2}\bigr)\alpha
  +\bigl(12b\sqrt{\log 2}+3b\sqrt{2\log(2/\delta)}\bigr)/\sqrt n$. -/
  have hthr : ∀ S : Fin n → 𝒳,
      2 * dudleyEntropyEstimate f S (htb S) α b
          + 3 * (b * Real.sqrt (2 * Real.log (2 / δ) / n))
        ≤ (8 + 48 / (d - 2)) * α
          + (12 * b * Real.sqrt (Real.log 2)
            + 3 * b * Real.sqrt (2 * Real.log (2 / δ))) / Real.sqrt n := by
    intro S
    have hsq : Real.sqrt (2 * Real.log (2 / δ) / n)
        = Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n := Real.sqrt_div' _ hn0.le
    have hrhs : 2 * (4 * α + 12 / Real.sqrt n * (b / 2 * Real.sqrt (Real.log 2)
            + 2 / (d - 2) * A' ^ (d / 2) * α ^ (1 - d / 2)))
          + 3 * (b * (Real.sqrt (2 * Real.log (2 / δ)) / Real.sqrt n))
        = (8 + 48 / (d - 2)) * α
          + (12 * b * Real.sqrt (Real.log 2)
            + 3 * b * Real.sqrt (2 * Real.log (2 / δ))) / Real.sqrt n := by
      linear_combination (48 / (d - 2)) * hkey
    rw [hsq, ← hrhs]
    linarith [hdud S]
  /-- Step 5. By the tail bound of FoML (symmetrization, McDiarmid's inequality and
  Dudley's entropy integral), the event
  $\{2D_\alpha(F,S)+3b\sqrt{2\log(2/\delta)/n}\le\sup_i|\ldots|\}$ has probability at most
  $\delta$, and by Step 4 it contains the event of the statement. -/
  have hfinal : (8 + 48 / (d - 2)) * A' * (n : ℝ) ^ (-1 / d) = (8 + 48 / (d - 2)) * α := by
    rw [hαdef]
    ring
  rw [hfinal]
  have key : (Measure.pi fun _ : Fin n => μ).real
      {S : Fin n → Ω | 2 * dudleyEntropyEstimate f (X ∘ S) (htb (X ∘ S)) α b
          + 3 * (b * Real.sqrt (2 * Real.log (2 / δ) / n))
        ≤ uniformDeviation n f μ X (X ∘ S)} ≤ δ :=
    uniform_deviation_tail_bound_separable_of_dudley_delta f hf X hX hb hf_bound hf_cont hn
      hα hαb htb hnorm hδ hδ1
  refine (measureReal_mono fun S hS => ?_).trans key
  exact le_trans (hthr (X ∘ S)) hS

end Tail

/-! ## From sup-norm covers to empirical covering numbers -/

section SupCover

variable {ι : Type*} {𝒳 : Type*} {f : ι → 𝒳 → ℝ}

@[blueprint "lem:internal-cover"
  (statement := /-- \emph{From an improper cover to a proper cover.} Let $(f_i)_{i\in I}$ be
    a family of real functions on a set $\mathcal X$ and $C$ a finite set of functions
    $\mathcal X\to\mathbb R$ such that every $f_i$ has some $c\in C$ with
    $\sup_z|f_i(z)-c(z)|\le x$. Then there is a finite set $T\subseteq I$ with $|T|\le|C|$
    such that every $f_i$ has some $t\in T$ with $\sup_z|f_i(z)-f_t(z)|\le 2x$. -/)]
theorem exists_internal_cover {C : Finset (𝒳 → ℝ)} {x : ℝ}
    (hC : ∀ i, ∃ c ∈ C, ∀ z, |f i z - c z| ≤ x) :
    ∃ T : Finset ι, T.card ≤ C.card ∧ ∀ i, ∃ t ∈ T, ∀ z, |f i z - f t z| ≤ 2 * x := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, by simp, fun i => isEmptyElim i⟩
  /-- For every center $c$ that is within $x$ of some member of the family choose such a
  member $f_{\varphi(c)}$, and let $T:=\varphi(C)$. If $\sup_z|f_i(z)-c(z)|\le x$ with
  $c\in C$, then $\sup_z|f_i(z)-f_{\varphi(c)}(z)|\le 2x$ by the triangle inequality. -/
  have hsel : ∀ c : 𝒳 → ℝ, ∃ t : ι,
      (∃ i, ∀ z, |f i z - c z| ≤ x) → ∀ z, |f t z - c z| ≤ x := by
    intro c
    by_cases hc : ∃ i, ∀ z, |f i z - c z| ≤ x
    · obtain ⟨i, hi⟩ := hc
      exact ⟨i, fun _ => hi⟩
    · exact ⟨Classical.arbitrary ι, fun h => absurd h hc⟩
  choose φ hφ using hsel
  refine ⟨C.image φ, Finset.card_image_le, fun i => ?_⟩
  obtain ⟨c, hcC, hc⟩ := hC i
  refine ⟨φ c, Finset.mem_image_of_mem φ hcC, fun z => ?_⟩
  have h1 := abs_le.1 (hc z)
  have h2 := abs_le.1 (hφ c ⟨i, hc⟩ z)
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

@[blueprint "lem:empirical-totally-bounded"
  (statement := /-- \emph{Total boundedness of the empirical function space.} Let
    $F=(f_i)_{i\in I}$ be a family of real functions on $\mathcal X$ that has, for every
    $\varepsilon>0$, a finite set $C$ of functions $\mathcal X\to\mathbb R$ such that every
    $f_i$ is within $\varepsilon$ of a member of $C$ in the sup norm. Then for every sample
    $S\in\mathcal X^n$, $n\ge 1$, the class $F$ is totally bounded for the empirical
    pseudometric $\|\cdot\|_S$. -/)]
theorem empiricalFunctionSpace_totallyBounded_of_supCover {n : ℕ} (hn : 0 < n)
    (hcov : ∀ ε > 0, ∃ C : Finset (𝒳 → ℝ), ∀ i, ∃ c ∈ C, ∀ z, |f i z - c z| ≤ ε)
    (S : Fin n → 𝒳) : TotallyBounded (univ : Set (EmpiricalFunctionSpace f S)) := by
  /-- Let $\varepsilon>0$. By the lemma on proper covers there is a finite $T\subseteq I$
  such that every $f_i$ is within $2\varepsilon/3$ of some $f_t$, $t\in T$, in the sup norm,
  hence $\|f_i-f_t\|_S\le 2\varepsilon/3<\varepsilon$. -/
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨C, hC⟩ := hcov (ε / 3) (by positivity)
  obtain ⟨T, -, hT⟩ := exists_internal_cover hC
  refine ⟨(fun t => (⟨t⟩ : EmpiricalFunctionSpace f S)) '' (T : Set ι),
    T.finite_toSet.image _, fun q _ => ?_⟩
  obtain ⟨t, ht, hsup⟩ := hT q.index
  refine mem_iUnion₂.2 ⟨⟨t⟩, mem_image_of_mem _ (Finset.mem_coe.2 ht), ?_⟩
  rw [Metric.mem_ball]
  change empiricalDist S (f q.index) (f t) < ε
  exact lt_of_le_of_lt
    (empiricalDist_le_of_abs_sub_le hn S _ _ (by positivity) fun k => hsup (S k))
    (by linarith)

@[blueprint "lem:entropy-of-sup-cover"
  (statement := /-- \emph{Empirical entropy from sup-norm covers.} Let $F=(f_i)_{i\in I}$ be
    a family of real functions on $\mathcal X$, $A>0$, $d,b\in\mathbb R$, and assume that for
    every $x\in(0,b]$ there is a finite set $C_x$ of functions $\mathcal X\to\mathbb R$ with
    $|C_x|\le\exp\bigl((A/x)^d\bigr)$ such that every $f_i$ is within $x$ of a member of
    $C_x$ in the sup norm (an improper cover). Let $S\in\mathcal X^n$, $n\ge 1$, be a sample
    for which $F$ is totally bounded for $\|\cdot\|_S$, and let $N(F,S,x)$ be the least
    number of open $\|\cdot\|_S$-balls of radius $x$ with centers in $F$ that cover $F$.
    Then
    \[
      \log N(F,S,x)\le\Bigl(\frac{2A}{x}\Bigr)^d\qquad(0<x\le 2b).
    \] -/)]
theorem log_coveringNumber_le_of_supCover {n : ℕ} (hn : 0 < n) {b A d : ℝ} (hA : 0 < A)
    (hcov : ∀ x : ℝ, 0 < x → x ≤ b → ∃ C : Finset (𝒳 → ℝ),
      (C.card : ℝ) ≤ Real.exp ((A / x) ^ d) ∧ ∀ i, ∃ c ∈ C, ∀ z, |f i z - c z| ≤ x)
    (S : Fin n → 𝒳) (htb : TotallyBounded (univ : Set (EmpiricalFunctionSpace f S)))
    {x : ℝ} (hx : 0 < x) (hxb : x ≤ 2 * b) :
    Real.log (coveringNumber htb x) ≤ (2 * A / x) ^ d := by
  classical
  /-- Step 1 (a smaller scale). Let $0<y<x$. The cover $C_{y/2}$ and the lemma on proper
  covers give $T\subseteq I$ with $|T|\le\exp\bigl((2A/y)^d\bigr)$ such that every $f_i$ is
  within $y$ of some $f_t$, $t\in T$, in the sup norm. Then $\|f_i-f_t\|_S\le y<x$, so the
  open balls of radius $x$ around the $f_t$ cover $F$ and
  $\log N(F,S,x)\le(2A/y)^d$. -/
  have hstep : ∀ y ∈ Ioo (0 : ℝ) x, Real.log (coveringNumber htb x) ≤ (2 * A / y) ^ d := by
    rintro y ⟨hy0, hyx⟩
    obtain ⟨C, hCcard, hC⟩ := hcov (y / 2) (by positivity) (by linarith)
    obtain ⟨T, hTcard, hT⟩ := exists_internal_cover hC
    have hcover : (univ : Set (EmpiricalFunctionSpace f S))
        ⊆ ⋃ c ∈ T.image (fun t => (⟨t⟩ : EmpiricalFunctionSpace f S)), Metric.ball c x := by
      intro q _
      obtain ⟨t, ht, hsup⟩ := hT q.index
      refine mem_iUnion₂.2 ⟨⟨t⟩, Finset.mem_image_of_mem _ ht, ?_⟩
      rw [Metric.mem_ball]
      change empiricalDist S (f q.index) (f t) < x
      refine lt_of_le_of_lt (empiricalDist_le_of_abs_sub_le hn S _ _ hy0.le fun k => ?_) hyx
      exact (hsup (S k)).trans (le_of_eq (by ring))
    have hcard : (coveringNumber htb x : ℝ) ≤ Real.exp ((2 * A / y) ^ d) := by
      have h1 : coveringNumber htb x ≤ C.card :=
        (coveringNumber_le_card_of_cover htb hx _ hcover).trans
          (Finset.card_image_le.trans hTcard)
      have h2 : A / (y / 2) = 2 * A / y := by rw [div_div_eq_mul_div, mul_comm]
      rw [← h2]
      exact (Nat.cast_le.2 h1).trans hCcard
    rcases Nat.eq_zero_or_pos (coveringNumber htb x) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.rpow_nonneg (by positivity) _
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 hpos)).2 hcard
  /-- Step 2 (limit). The function $y\mapsto(2A/y)^d$ is continuous at $x>0$; let
  $y\uparrow x$ in Step 1. -/
  have hcont : ContinuousAt (fun y : ℝ => (2 * A / y) ^ d) x := by
    refine ContinuousAt.rpow_const (continuousAt_const.div continuousAt_id hx.ne')
      (Or.inl (div_pos (by positivity) hx).ne')
  have htend : Filter.Tendsto (fun y : ℝ => (2 * A / y) ^ d) (nhdsWithin x (Iio x))
      (nhds ((2 * A / x) ^ d)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hx] with y hy using hstep y hy

@[blueprint "lem:sup-dense-sequence"
  (statement := /-- \emph{A countable sup-norm dense subfamily.} Let $(f_i)_{i\in I}$ be a
    nonempty family of real functions on $\mathcal X$ that has, for every $\varepsilon>0$, a
    finite set $C$ of functions $\mathcal X\to\mathbb R$ such that every $f_i$ is within
    $\varepsilon$ of a member of $C$ in the sup norm. Then there is a sequence
    $(i_k)_{k\in\mathbb N}$ in $I$ such that for every $i\in I$ and $\varepsilon>0$ there is
    $k$ with $\sup_z|f_i(z)-f_{i_k}(z)|\le\varepsilon$. -/)]
theorem exists_seq_supDense [Nonempty ι]
    (hcov : ∀ ε > 0, ∃ C : Finset (𝒳 → ℝ), ∀ i, ∃ c ∈ C, ∀ z, |f i z - c z| ≤ ε) :
    ∃ g : ℕ → ι, ∀ i, ∀ ε > 0, ∃ k, ∀ z, |f i z - f (g k) z| ≤ ε := by
  /-- For every $m\in\mathbb N$ the lemma on proper covers gives a finite $T_m\subseteq I$
  such that every $f_i$ is within $1/(m+1)$ of some $f_t$, $t\in T_m$. The set
  $\bigcup_m T_m$ is countable and nonempty; enumerate it. -/
  have hint : ∀ m : ℕ, ∃ T : Finset ι,
      ∀ i, ∃ t ∈ T, ∀ z, |f i z - f t z| ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨C, hC⟩ := hcov (1 / ((m : ℝ) + 1) / 2) (by positivity)
    obtain ⟨T, -, hT⟩ := exists_internal_cover hC
    refine ⟨T, fun i => ?_⟩
    obtain ⟨t, ht, hsup⟩ := hT i
    exact ⟨t, ht, fun z => (hsup z).trans (le_of_eq (by ring))⟩
  choose T hT using hint
  have hcount : (⋃ m, (T m : Set ι)).Countable :=
    countable_iUnion fun m => (T m).countable_toSet
  have hne : (⋃ m, (T m : Set ι)).Nonempty := by
    obtain ⟨t, ht, -⟩ := hT 0 (Classical.arbitrary ι)
    exact ⟨t, mem_iUnion.2 ⟨0, Finset.mem_coe.2 ht⟩⟩
  obtain ⟨g, hg⟩ := hcount.exists_eq_range hne
  refine ⟨g, fun i ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨t, ht, hsup⟩ := hT m i
  have htg : t ∈ range g := by
    rw [← hg]
    exact mem_iUnion.2 ⟨m, Finset.mem_coe.2 ht⟩
  obtain ⟨k, rfl⟩ := htg
  exact ⟨k, fun z => (hsup z).trans hm.le⟩

end SupCover

/-! ## The chaining rate for a class with sup-norm covers at every scale -/

section Chaining

variable {Ω : Type*} [MeasurableSpace Ω] {H : Type*}

@[blueprint "lem:deviation-sup-close"
  (statement := /-- \emph{Deviations of uniformly close functions.} Let $(\Omega,P)$ be a
    probability space, $u,v:\Omega\to\mathbb R$ integrable with
    $\sup_x|u(x)-v(x)|\le\varepsilon$, and $z_1,\dots,z_N\in\Omega$. Then
    \[
      \Bigl|\Bigl(\frac1N\sum_{n=1}^N u(z_n)-\mathbb E\,u(Z)\Bigr)
        -\Bigl(\frac1N\sum_{n=1}^N v(z_n)-\mathbb E\,v(Z)\Bigr)\Bigr|\le 2\varepsilon .
    \] -/)]
theorem abs_deviation_sub_deviation_le (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ}
    {u v : Ω → ℝ} (hu : Integrable u P) (hv : Integrable v P) {ε : ℝ}
    (huv : ∀ x, |u x - v x| ≤ ε) (ω : Fin N → Ω) :
    |((∑ n, u (ω n)) / (N : ℝ) - ∫ x, u x ∂P)
        - ((∑ n, v (ω n)) / (N : ℝ) - ∫ x, v x ∂P)| ≤ 2 * ε := by
  have hε : 0 ≤ ε := by
    obtain ⟨x⟩ := P.nonempty_of_neZero
    exact (abs_nonneg _).trans (huv x)
  /-- Step 1 (empirical means). $|\frac1N\sum_n u(z_n)-\frac1N\sum_n v(z_n)|
  \le\frac1N\sum_n|u(z_n)-v(z_n)|\le\varepsilon$. -/
  have hemp : |(∑ n, u (ω n)) / (N : ℝ) - (∑ n, v (ω n)) / (N : ℝ)| ≤ ε := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg N) hε ?_
    calc |∑ n, (u (ω n) - v (ω n))|
        ≤ ∑ n, |u (ω n) - v (ω n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : Fin N, ε := Finset.sum_le_sum fun n _ => huv (ω n)
      _ = ε * N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  /-- Step 2 (means). $|\mathbb E\,u(Z)-\mathbb E\,v(Z)|\le\mathbb E|u(Z)-v(Z)|
  \le\varepsilon$; conclude by the triangle inequality. -/
  have hint : |∫ x, u x ∂P - ∫ x, v x ∂P| ≤ ε := by
    rw [← integral_sub hu hv]
    calc |∫ x, (u x - v x) ∂P|
        ≤ ∫ x, |u x - v x| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _x, ε ∂P := integral_mono (hu.sub hv).abs (integrable_const ε) huv
      _ = ε := by simp
  have h1 := abs_le.1 hemp
  have h2 := abs_le.1 hint
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

@[blueprint "thm:uniform-deviation-chaining-cover"
  (statement := /-- \emph{Uniform deviation from sup-norm covers at every scale (chaining).}
    Let $(\Omega,P)$ be a probability space, $\mathcal H$ an arbitrary set and
    $\ell_h:\Omega\to\mathbb R$ ($h\in\mathcal H$) measurable losses with $|\ell_h|\le b$,
    $b>0$. Let $A>0$ and $d>2$, and assume that for every scale $x\in(0,b]$ there is a
    finite set $C_x$ of functions $\Omega\to\mathbb R$ with
    \[
      \log|C_x|\le\Bigl(\frac Ax\Bigr)^d
    \]
    that covers the losses up to $x$ in the sup norm: every $h$ has some $c\in C_x$ with
    $\sup_{z\in\Omega}|\ell_h(z)-c(z)|\le x$ (an improper cover: the centers need not be
    losses of the class, nor measurable). Let $Z_1,\dots,Z_N$ be i.i.d.\ from $P$ with
    $(4A/b)^d<N$, and $\alpha\in(0,1]$ (for $\alpha>1$ there is nothing to prove). Then
    \[
      \mathbb P^*\Bigl(\exists h\in\mathcal H:\
        \Bigl|\frac1N\sum_{n=1}^N\ell_h(Z_n)-\mathbb E\,\ell_h(Z)\Bigr|>U_N\Bigr)\le\alpha,
      \qquad
      U_N:=\Bigl(8+\frac{48}{d-2}\Bigr)\,2A\,N^{-1/d}
        +\frac{12\,b\sqrt{\log 2}+3\,b\sqrt{2\log(2/\alpha)}}{\sqrt N},
    \]
    where $\mathbb P^*$ is the outer probability (the event need not be measurable). The
    constant $A'=2A$ is the price of passing from improper sup-norm covers to covers of the
    empirical function space by open balls with centers in the class. -/)]
theorem uniform_deviation_chaining (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} {b : ℝ}
    (hb : 0 < b) {ℓ : H → Ω → ℝ} (hℓm : ∀ h, Measurable (ℓ h)) (hℓb : ∀ h x, |ℓ h x| ≤ b)
    {A d : ℝ} (hA : 0 < A) (hd : 2 < d)
    (hcov : ∀ x : ℝ, 0 < x → x ≤ b → ∃ C : Finset (Ω → ℝ),
      (C.card : ℝ) ≤ Real.exp ((A / x) ^ d) ∧ ∀ h, ∃ c ∈ C, ∀ z, |ℓ h z - c z| ≤ x)
    (hN : (4 * A / b) ^ d < N) {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ h, (8 + 48 / (d - 2)) * (2 * A) * (N : ℝ) ^ (-1 / d)
              + (12 * b * Real.sqrt (Real.log 2)
                + 3 * b * Real.sqrt (2 * Real.log (2 / α))) / Real.sqrt N
            < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|}
      ≤ α := by
  rcases lt_or_ge 1 α with h1 | hα1
  · exact measureReal_le_one.trans h1.le
  rcases isEmpty_or_nonempty H with hH | hH
  · refine (measureReal_mono (s₂ := ∅) ?_).trans (by simpa using hα.le)
    rintro ω ⟨h, -⟩
    exact hH.elim h
  have hΩ : Nonempty Ω := P.nonempty_of_neZero
  have hNpos : 0 < N := by
    have h1 : (0 : ℝ) < (4 * A / b) ^ d := Real.rpow_pos_of_pos (by positivity) _
    exact_mod_cast h1.trans hN
  have hint : ∀ h, Integrable (ℓ h) P := fun h =>
    Integrable.of_mem_Icc (-b) b (hℓm h).aemeasurable
      (ae_of_all _ fun x => abs_le.1 (hℓb h x))
  /-- Step 1 (a countable dense subfamily). The covers give, for every $\varepsilon>0$, a
  finite sup-norm $\varepsilon$-cover of the losses. By the lemma on countable dense
  subfamilies there is a sequence $(h_k)_{k\in\mathbb N}$ in $\mathcal H$ such that every
  $\ell_h$ is a uniform limit of losses $\ell_{h_k}$. -/
  have hcov₀ : ∀ ε > 0, ∃ C : Finset (Ω → ℝ), ∀ h, ∃ c ∈ C, ∀ z, |ℓ h z - c z| ≤ ε := by
    intro ε hε
    obtain ⟨C, -, hC⟩ := hcov (min ε b) (lt_min hε hb) (min_le_right _ _)
    refine ⟨C, fun h => ?_⟩
    obtain ⟨c, hcC, hc⟩ := hC h
    exact ⟨c, hcC, fun z => (hc z).trans (min_le_left _ _)⟩
  obtain ⟨g, hg⟩ := exists_seq_supDense hcov₀
  /-- Step 2 (entropy of the subfamily). The covers of the class also cover the subfamily
  $F:=(\ell_{h_k})_k$. Hence, for every sample $S$, $F$ is totally bounded for
  $\|\cdot\|_S$ and $\log N(F,S,x)\le(2A/x)^d$ for $0<x\le b/2$, by the lemmas on total
  boundedness and on the empirical entropy. -/
  have hcovg : ∀ x : ℝ, 0 < x → x ≤ b → ∃ C : Finset (Ω → ℝ),
      (C.card : ℝ) ≤ Real.exp ((A / x) ^ d)
        ∧ ∀ k : ℕ, ∃ c ∈ C, ∀ z, |ℓ (g k) z - c z| ≤ x := by
    intro x hx hxb
    obtain ⟨C, hCcard, hC⟩ := hcov x hx hxb
    exact ⟨C, hCcard, fun k => hC (g k)⟩
  have hcovg₀ : ∀ ε > 0, ∃ C : Finset (Ω → ℝ),
      ∀ k : ℕ, ∃ c ∈ C, ∀ z, |ℓ (g k) z - c z| ≤ ε := by
    intro ε hε
    obtain ⟨C, hC⟩ := hcov₀ ε hε
    exact ⟨C, fun k => hC (g k)⟩
  have htb : ∀ S : Fin N → Ω, TotallyBounded
      (univ : Set (EmpiricalFunctionSpace (fun k : ℕ => ℓ (g k)) S)) := fun S =>
    empiricalFunctionSpace_totallyBounded_of_supCover hNpos hcovg₀ S
  have hent : ∀ (S : Fin N → Ω) (x : ℝ), 0 < x → x ≤ b / 2 →
      Real.log (coveringNumber (htb S) x) ≤ (2 * A / x) ^ d := fun S x hx hxb =>
    log_coveringNumber_le_of_supCover hNpos hA hcovg S (htb S) hx (by linarith)
  /-- Step 3 (chaining for the subfamily). The index set $\mathbb N$ is discrete, hence
  separable and first countable, and every function on it is continuous. By the uniform
  deviation bound under polynomial entropy with $A'=2A$, $X=\mathrm{id}$ and $n=N$ (note
  $(2A'/b)^d=(4A/b)^d<N$), the event
  $\{\sup_k|\frac1N\sum_n\ell_{h_k}(Z_n)-\mathbb E\,\ell_{h_k}(Z)|\ge U_N\}$ has probability
  at most $\alpha$. -/
  have hlarge : (2 * (2 * A) / b) ^ d < N := by
    have h4 : 2 * (2 * A) / b = 4 * A / b := by ring
    rw [h4]
    exact hN
  have key := uniform_deviation_tail_bound_of_polynomial_entropy (μ := P)
    (fun k : ℕ => ℓ (g k)) (fun k => hℓm (g k)) id measurable_id hb
    (fun k x => hℓb (g k) x) (fun _ => continuous_of_discreteTopology) hNpos htb
    (by positivity : 0 < 2 * A) hd hent hlarge hα hα1
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (8 + 48 / (d - 2)) * (2 * A) * (N : ℝ) ^ (-1 / d)
      + (12 * b * Real.sqrt (Real.log 2)
        + 3 * b * Real.sqrt (2 * Real.log (2 / α))) / Real.sqrt N := ⟨_, rfl⟩
  rw [← hU] at key ⊢
  /-- Step 4 (transfer to the class). It suffices to show that the event of the statement
  is contained in the event of Step 3. Fix a sample and $h$ with deviation
  $D_h:=|\frac1N\sum_n\ell_h(Z_n)-\mathbb E\,\ell_h(Z)|>U_N$, and choose $k$ with
  $\sup_z|\ell_h(z)-\ell_{h_k}(z)|\le(D_h-U_N)/2$. By the lemma on deviations of uniformly
  close functions, $D_{h_k}\ge D_h-(D_h-U_N)=U_N$. The deviations $D_{h_k}$ are bounded by
  $2b$, so $U_N\le D_{h_k}\le\sup_k D_{h_k}$. -/
  refine (measureReal_mono ?_).trans key
  rintro ω ⟨h, hlt⟩
  change U ≤ uniformDeviation N (fun k : ℕ => ℓ (g k)) P id (id ∘ ω)
  obtain ⟨k, hk⟩ := hg h ((|(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P| - U) / 2)
    (by linarith)
  have hdiff := abs_deviation_sub_deviation_le P (hint h) (hint (g k)) hk ω
  have htri := abs_sub_abs_le_abs_sub ((∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P)
    ((∑ n, ℓ (g k) (ω n)) / (N : ℝ) - ∫ x, ℓ (g k) x ∂P)
  have hUk : U ≤ |(∑ n, ℓ (g k) (ω n)) / (N : ℝ) - ∫ x, ℓ (g k) x ∂P| := by linarith
  have hbdd : BddAbove (range fun j : ℕ =>
      |(N : ℝ)⁻¹ * ∑ n : Fin N, ℓ (g j) (ω n) - ∫ x, ℓ (g j) x ∂P|) := by
    refine ⟨b + b, ?_⟩
    rintro _ ⟨j, rfl⟩
    have h1 : |(N : ℝ)⁻¹ * ∑ n : Fin N, ℓ (g j) (ω n)| ≤ b :=
      abs_normalized_fin_sum_le hNpos (fun _ x => ℓ (g j) x) ω fun _ x => hℓb (g j) x
    have h2 : |∫ x, ℓ (g j) x ∂P| ≤ b := by
      calc |∫ x, ℓ (g j) x ∂P|
          ≤ ∫ x, |ℓ (g j) x| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _x, b ∂P := integral_mono (hint (g j)).abs (integrable_const b) (hℓb (g j))
        _ = b := by simp
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    exact abs_le.2 ⟨by linarith [h1'.1, h2'.2], by linarith [h1'.2, h2'.1]⟩
  calc U ≤ |(∑ n, ℓ (g k) (ω n)) / (N : ℝ) - ∫ x, ℓ (g k) x ∂P| := hUk
    _ = |(N : ℝ)⁻¹ * ∑ n : Fin N, ℓ (g k) (ω n) - ∫ x, ℓ (g k) x ∂P| := by
        rw [div_eq_inv_mul]
    _ ≤ uniformDeviation N (fun k : ℕ => ℓ (g k)) P id (id ∘ ω) := le_ciSup hbdd k

@[blueprint "thm:erm-chaining"
  (statement := /-- \emph{Learning rate of ERM by chaining: the rate $N^{-1/d}$.} Let
    $(\Omega,P)$ be a probability space, $\mathcal H$ an arbitrary set and
    $\ell_h:\Omega\to\mathbb R$ ($h\in\mathcal H$) measurable losses with $|\ell_h|\le b$,
    $b>0$. Let $A>0$ and $d>2$, and assume that for every scale $x\in(0,b]$ the losses are
    covered up to $x$ in the sup norm by a finite set $C_x$ of functions
    $\Omega\to\mathbb R$ with $\log|C_x|\le(A/x)^d$ (an improper cover). Let
    $Z_1,\dots,Z_N$ be i.i.d.\ from $P$ with $(4A/b)^d<N$, $\alpha\in(0,1]$ (for
    $\alpha>1$ there is nothing to prove),
    $R(h):=\mathbb E\,\ell_h(Z)$, $\widehat R_N(h):=\frac1N\sum_{n=1}^N\ell_h(Z_n)$ and
    \[
      U_N:=\Bigl(8+\frac{48}{d-2}\Bigr)\,2A\,N^{-1/d}
        +\frac{12\,b\sqrt{\log 2}+3\,b\sqrt{2\log(2/\alpha)}}{\sqrt N} .
    \]
    Then with (inner) probability at least $1-\alpha$ over the sample, for every $\xi$ and
    every $\xi$-approximate minimizer $\hat h$ of $\widehat R_N$ over $\mathcal H$,
    \[
      R(\hat h)\le\inf_{h\in\mathcal H}R(h)+2U_N+\xi .
    \]
    Since $d>2$, $N^{-1/2}=o(N^{-1/d})$: the excess risk is
    $O\bigl(N^{-1/d}+\sqrt{\log(1/\alpha)/N}\bigr)+\xi$, the rate of the paper, with no
    logarithmic factor in $N$. No measurable selection of $\hat h$ is needed: the
    exceptional event is contained in the event of the uniform deviation bound. -/)]
theorem erm_excess_risk_le_chaining (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} {b : ℝ}
    (hb : 0 < b) {ℓ : H → Ω → ℝ} (hℓm : ∀ h, Measurable (ℓ h)) (hℓb : ∀ h x, |ℓ h x| ≤ b)
    {A d : ℝ} (hA : 0 < A) (hd : 2 < d)
    (hcov : ∀ x : ℝ, 0 < x → x ≤ b → ∃ C : Finset (Ω → ℝ),
      (C.card : ℝ) ≤ Real.exp ((A / x) ^ d) ∧ ∀ h, ∃ c ∈ C, ∀ z, |ℓ h z - c z| ≤ x)
    (hN : (4 * A / b) ^ d < N) {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ (ξ : ℝ) (hhat : H),
          (∀ h, (∑ n, ℓ hhat (ω n)) / (N : ℝ) ≤ (∑ n, ℓ h (ω n)) / (N : ℝ) + ξ) ∧
          ∃ h, ∫ x, ℓ h x ∂P
              + 2 * ((8 + 48 / (d - 2)) * (2 * A) * (N : ℝ) ^ (-1 / d)
                + (12 * b * Real.sqrt (Real.log 2)
                  + 3 * b * Real.sqrt (2 * Real.log (2 / α))) / Real.sqrt N)
              + ξ
            < ∫ x, ℓ hhat x ∂P}
      ≤ α := by
  /-- By the ERM inequality, the exceptional event is contained in the event
  $\{\exists h:\ |\widehat R_N(h)-R(h)|>U_N\}$, which has outer probability at most $\alpha$
  by the uniform deviation bound from sup-norm covers at every scale. -/
  refine (measureReal_mono ?_).trans
    (uniform_deviation_chaining P hb hℓm hℓb hA hd hcov hN hα)
  rintro ω ⟨ξ, hhat, hmin, h0, hlt⟩
  change ∃ h, _ < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|
  by_contra hnot
  have hdev : ∀ h, |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|
      ≤ (8 + 48 / (d - 2)) * (2 * A) * (N : ℝ) ^ (-1 / d)
        + (12 * b * Real.sqrt (Real.log 2)
          + 3 * b * Real.sqrt (2 * Real.log (2 / α))) / Real.sqrt N := fun h => by
    by_contra hh
    exact hnot ⟨h, not_le.1 hh⟩
  exact absurd (erm_risk_le (R := fun h => ∫ x, ℓ h x ∂P)
    (Rhat := fun h => (∑ n, ℓ h (ω n)) / (N : ℝ)) hdev hmin h0) (not_le.2 hlt)

end Chaining

/-! ## The chaining rate for Lipschitz losses on a state space with small nets -/

section Geometric

variable {Ω : Type*} [MeasurableSpace Ω] {H : Type*} {S : Type*} [PseudoMetricSpace S]
  [MeasurableSpace S] [OpensMeasurableSpace S]

@[blueprint "thm:flat-geom-chaining"
  (statement := /-- \emph{Geometric learning rate of ERM by chaining.} Let $(\Omega,P)$ be a
    probability space, $S$ a pseudometric space with its Borel sets (the represented state
    space) and $\sigma:\Omega\to S$ a measurable map. Let $b>0$, $L\ge 0$, and let the losses
    be $\ell_h(x)=f_h(\sigma(x))$ ($h\in\mathcal H$, an arbitrary set), where every
    $f_h:S\to[0,b]$ satisfies $|f_h(s)-f_h(s')|\le L\,d(s,s')$. Let $A>0$ and $d>2$, and
    assume that for every scale $x\in(0,b]$ there are a radius $\rho$, a $\rho$-net
    $z_1,\dots,z_M$ of $S$ and an integer $k\ge 1$ with
    \[
      L\rho+\frac bk\le x\qquad\text{and}\qquad M\log(k+1)\le\Bigl(\frac Ax\Bigr)^d .
    \]
    Let $Z_1,\dots,Z_N$ be i.i.d.\ from $P$ with $(4A/b)^d<N$, $\alpha\in(0,1]$ (for
    $\alpha>1$ there is nothing to prove), $R(h):=\mathbb E\,\ell_h(Z)$,
    $\widehat R_N(h):=\frac1N\sum_{n=1}^N\ell_h(Z_n)$ and
    \[
      U_N:=\Bigl(8+\frac{48}{d-2}\Bigr)\,2A\,N^{-1/d}
        +\frac{12\,b\sqrt{\log 2}+3\,b\sqrt{2\log(2/\alpha)}}{\sqrt N} .
    \]
    Then with (inner) probability at least $1-\alpha$ over the sample, for every $\xi$ and
    every $\xi$-approximate minimizer $\hat h$ of $\widehat R_N$,
    \[
      R(\hat h)\le\inf_{h\in\mathcal H}R(h)+2U_N+\xi .
    \]

    \emph{The entropy hypothesis (not formalized).} If the state space has $\rho$-nets of
    $M(\rho)\le(D/\rho)^{d_0}$ points for all small $\rho$ (doubling dimension $d_0$), then
    $\rho=x/(2L)$ and $k=\lceil 2b/x\rceil$ give
    $M\log(k+1)\le(2LD/x)^{d_0}\log(4b/x)$. Because of the factor $\log(4b/x)$ of this grid
    cover, this verifies the hypothesis for every $d>d_0$ (with $A$ depending on $d-d_0$),
    but in general not for $d=d_0$: the theorem then gives the rate $N^{-1/d}$ for every
    $d>\max(d_0,2)$. The exact exponent $d=d_0$ needs a cover of the Lipschitz class without
    the logarithmic factor (a multi-scale cover along nested nets, in the spirit of
    Kolmogorov--Tikhomirov), which is not formalized. -/)]
theorem erm_excess_risk_le_lipschitz_chaining (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} {b : ℝ} (hb : 0 < b) {L : ℝ} (hL : 0 ≤ L) {A d : ℝ} (hA : 0 < A) (hd : 2 < d)
    (hnet : ∀ x : ℝ, 0 < x → x ≤ b → ∃ (M k : ℕ) (z : Fin M → S) (ρ : ℝ),
      0 < k ∧ (∀ s, ∃ i, dist s (z i) ≤ ρ) ∧ L * ρ + b / k ≤ x
        ∧ M * Real.log (k + 1) ≤ (A / x) ^ d)
    {σ : Ω → S} (hσ : Measurable σ) {f : H → S → ℝ} (hf : ∀ h s, f h s ∈ Icc (0 : ℝ) b)
    (hfL : ∀ h s s', |f h s - f h s'| ≤ L * dist s s') (hN : (4 * A / b) ^ d < N) {α : ℝ}
    (hα : 0 < α) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ (ξ : ℝ) (hhat : H),
          (∀ h, (∑ n, f hhat (σ (ω n))) / (N : ℝ) ≤ (∑ n, f h (σ (ω n))) / (N : ℝ) + ξ) ∧
          ∃ h, ∫ x, f h (σ x) ∂P
              + 2 * ((8 + 48 / (d - 2)) * (2 * A) * (N : ℝ) ^ (-1 / d)
                + (12 * b * Real.sqrt (Real.log 2)
                  + 3 * b * Real.sqrt (2 * Real.log (2 / α))) / Real.sqrt N)
              + ξ
            < ∫ x, f hhat (σ x) ∂P}
      ≤ α := by
  classical
  /-- Step 1 (measurability and boundedness of the losses). Every $f_h$ is Lipschitz, hence
  continuous, hence Borel measurable, so $\ell_h=f_h\circ\sigma$ is measurable; and
  $0\le\ell_h\le b$. -/
  have hfm : ∀ h, Measurable (f h) := fun h => by
    have hlip : LipschitzWith L.toNNReal (f h) := LipschitzWith.of_dist_le_mul fun s s' => by
      rw [Real.dist_eq, Real.coe_toNNReal L hL]
      exact hfL h s s'
    exact hlip.continuous.measurable
  have hℓb : ∀ h x, |f h (σ x)| ≤ b := fun h x =>
    abs_le.2 ⟨by linarith [(hf h (σ x)).1], (hf h (σ x)).2⟩
  /-- Step 2 (covers at every scale). Let $x\in(0,b]$ and $\rho$, $z_1,\dots,z_M$, $k$ as in
  the hypothesis. By the corollary on the sup-norm covering number of a Lipschitz class
  there are $(k+1)^M$ functions $g_v:S\to[0,b]$ such that every $f_h$ is within
  $L\rho+b/k\le x$ of some $g_v$ in the sup norm. The functions $g_v\circ\sigma$ cover the
  losses up to $x$, and their number is at most
  $(k+1)^M=\exp(M\log(k+1))\le\exp\bigl((A/x)^d\bigr)$. -/
  have hcov : ∀ x : ℝ, 0 < x → x ≤ b → ∃ C : Finset (Ω → ℝ),
      (C.card : ℝ) ≤ Real.exp ((A / x) ^ d)
        ∧ ∀ h, ∃ c ∈ C, ∀ z, |f h (σ z) - c z| ≤ x := by
    intro x hx hxb
    obtain ⟨M, k, z, ρ, hk, hz, hscale, hcard⟩ := hnet x hx hxb
    obtain ⟨g, hgcard, -, hg⟩ := exists_lipschitz_cover_of_net hz hb hL hk
    refine ⟨Finset.univ.image fun (v : Fin M → Fin (k + 1)) (ω : Ω) => g v (σ ω), ?_,
      fun h => ?_⟩
    · have h1 : (Finset.univ.image
          fun (v : Fin M → Fin (k + 1)) (ω : Ω) => g v (σ ω)).card ≤ (k + 1) ^ M := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ, hgcard]
      have h2 : ((Finset.univ.image
          fun (v : Fin M → Fin (k + 1)) (ω : Ω) => g v (σ ω)).card : ℝ)
          ≤ ((k : ℝ) + 1) ^ M := by
        exact_mod_cast h1
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc ((Finset.univ.image
            fun (v : Fin M → Fin (k + 1)) (ω : Ω) => g v (σ ω)).card : ℝ)
          ≤ ((k : ℝ) + 1) ^ M := h2
        _ = Real.exp (M * Real.log (k + 1)) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hk1, Real.rpow_natCast]
        _ ≤ Real.exp ((A / x) ^ d) := Real.exp_le_exp.2 hcard
    · obtain ⟨v, hv⟩ := hg (f h) (hf h) (hfL h)
      exact ⟨fun ω => g v (σ ω), Finset.mem_image_of_mem _ (Finset.mem_univ v),
        fun z => (hv (σ z)).trans hscale⟩
  /-- Step 3. Apply the learning rate of ERM by chaining to the losses
  $\ell_h=f_h\circ\sigma$. -/
  exact erm_excess_risk_le_chaining P hb (ℓ := fun h x => f h (σ x))
    (fun h => (hfm h).comp hσ) hℓb hA hd hcov hN hα

end Geometric

end LeanStatProve.Hier
