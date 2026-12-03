import Mathlib
import Architect

/-!
# Pinsker's inequality for finite distributions

Mathlib has the Kullback-Leibler divergence of measures (`InformationTheory.klDiv`) and the
total variation distance (`MeasureTheory.tvDist`), but not Pinsker's inequality. This file
proves it for probability vectors on a finite type, in the form
`(∑ a, |Q a - P a|) ^ 2 ≤ 2 * ∑ a, Q a * log (Q a / P a)`.

The proof is the classical one: the scalar inequality
`3 * (x - 1) ^ 2 ≤ (4 + 2 * x) * klFun x` for `0 ≤ x`, with `klFun x = x * log x + 1 - x`,
followed by the Cauchy-Schwarz inequality.

This file is independent of the rest of the project (it imports only Mathlib).
-/

open Finset InformationTheory

namespace LeanStatProve

@[blueprint "lem:log-ge-pade"
  (statement := /-- For every real $y\ge 1$,
    \[
      2(y-1)\le (y+1)\log y,
    \]
    i.e.\ $\log y\ge 2(y-1)/(y+1)$. -/)]
theorem two_mul_sub_one_le_add_one_mul_log {y : ℝ} (hy : 1 ≤ y) :
    2 * (y - 1) ≤ (y + 1) * Real.log y := by
  /-- This is the bound $2t/(t+2)\le\log(1+t)$ for $t\ge 0$ (in Mathlib) at $t=y-1$,
  multiplied by $y+1>0$. -/
  have h := Real.le_log_one_add_of_nonneg (x := y - 1) (by linarith)
  have hpos : 0 < y + 1 := by linarith
  have e1 : (1 : ℝ) + (y - 1) = y := by ring
  have e2 : y - 1 + 2 = y + 1 := by ring
  rw [e1, e2, div_le_iff₀ hpos] at h
  linarith

@[blueprint "lem:log-le-pade"
  (statement := /-- For every real $0<y\le 1$,
    \[
      (y+1)\log y\le 2(y-1),
    \]
    i.e.\ $\log y\le 2(y-1)/(y+1)$. -/)]
theorem add_one_mul_log_le_two_mul_sub_one {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1) :
    (y + 1) * Real.log y ≤ 2 * (y - 1) := by
  /-- Apply the bound for arguments at least $1$ to $1/y\ge 1$:
  $2(1/y-1)\le -(1/y+1)\log y$. -/
  have h := two_mul_sub_one_le_add_one_mul_log ((one_le_inv₀ hy0).mpr hy)
  rw [Real.log_inv] at h
  /-- Multiply by $y>0$: $2(1-y)\le -(1+y)\log y$. -/
  have h' := mul_le_mul_of_nonneg_left h hy0.le
  have hyy : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0.ne'
  have e1 : y * (2 * (y⁻¹ - 1)) = 2 * (y * y⁻¹) - 2 * y := by ring
  have e2 : y * ((y⁻¹ + 1) * -Real.log y) = -(y * y⁻¹) * Real.log y - y * Real.log y := by
    ring
  rw [e1, e2, hyy] at h'
  linarith

@[blueprint "lem:pinsker-scalar"
  (statement := /-- \emph{Scalar inequality behind Pinsker's inequality.} Let
    $\varphi(x)=x\log x+1-x$ (with $\varphi(0)=1$). For every real $x\ge 0$,
    \[
      3(x-1)^2\le (4+2x)\,\varphi(x).
    \] -/)]
theorem three_mul_sub_one_sq_le_klFun {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 ≤ (4 + 2 * x) * klFun x := by
  /-- Let $g(y)=(4+2y)\varphi(y)-3(y-1)^2$. It is continuous on $\mathbb R$, $g(1)=0$, and for
  $y\ne 0$ it is differentiable with
  $g'(y)=2\varphi(y)+(4+2y)\log y-6(y-1)=4\bigl((y+1)\log y-2(y-1)\bigr)$. -/
  set g : ℝ → ℝ := fun y => (4 + 2 * y) * klFun y - 3 * ((y - 1) * (y - 1)) with hg
  have hderiv : ∀ y : ℝ, y ≠ 0 →
      HasDerivAt g (4 * ((y + 1) * Real.log y - 2 * (y - 1))) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => 4 + 2 * y) (2 * 1) y :=
      ((hasDerivAt_id' y).const_mul (2 : ℝ)).const_add (4 : ℝ)
    have h2 : HasDerivAt klFun (Real.log y) y := hasDerivAt_klFun hy
    have h3 : HasDerivAt (fun y : ℝ => y - 1) 1 y := (hasDerivAt_id' y).sub_const 1
    have h4 : HasDerivAt g (2 * 1 * klFun y + (4 + 2 * y) * Real.log y
        - 3 * (1 * (y - 1) + (y - 1) * 1)) y :=
      (h1.mul h2).sub ((h3.mul h3).const_mul (3 : ℝ))
    exact h4.congr_deriv (by rw [klFun_apply]; ring)
  have hcont : Continuous g := by
    change Continuous (fun y : ℝ => (4 + 2 * y) * klFun y - 3 * ((y - 1) * (y - 1)))
    fun_prop
  have hg1 : g 1 = 0 := by
    change (4 + 2 * (1 : ℝ)) * klFun 1 - 3 * ((1 - 1) * (1 - 1)) = 0
    rw [klFun_one]
    ring
  /-- For $y>1$, $g'(y)\ge 0$ since $2(y-1)\le(y+1)\log y$; hence $g$ is nondecreasing on
  $[1,\infty)$. -/
  have hmono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont.continuousOn ?_ ?_
    · intro y hy
      rw [interior_Ici] at hy
      have hy1 : (1 : ℝ) < y := hy
      exact (hderiv y (by linarith)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy1 : (1 : ℝ) < y := hy
      rw [(hderiv y (by linarith)).deriv]
      have := two_mul_sub_one_le_add_one_mul_log hy1.le
      linarith
  /-- For $0<y<1$, $g'(y)\le 0$ since $(y+1)\log y\le 2(y-1)$; hence $g$ is nonincreasing on
  $[0,1]$ (it is continuous at $0$). -/
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont.continuousOn ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      exact (hderiv y hy.1.ne').differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hderiv y hy.1.ne').deriv]
      have := add_one_mul_log_le_two_mul_sub_one hy.1 hy.2.le
      linarith
  /-- Therefore $g(x)\ge g(1)=0$ for every $x\ge 0$, which is the claim. -/
  have hgx : 0 ≤ g x := by
    rcases le_total x 1 with h | h
    · have := hanti (Set.mem_Icc.mpr ⟨hx, h⟩) (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) h
      rw [hg1] at this
      exact this
    · have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
      rw [hg1] at this
      exact this
  have hgx' : 0 ≤ (4 + 2 * x) * klFun x - 3 * ((x - 1) * (x - 1)) := hgx
  have e : (x - 1) ^ 2 = (x - 1) * (x - 1) := by ring
  rw [e]
  linarith

variable {A : Type*} [Fintype A]

@[blueprint "lem:pinsker-fin"
  (statement := /-- \emph{Pinsker's inequality.} Let $Q,P$ be probability vectors on a finite
    set such that $P(a)=0$ implies $Q(a)=0$. Then
    \[
      \Bigl(\sum_a|Q(a)-P(a)|\Bigr)^2\le 2\sum_a Q(a)\log\frac{Q(a)}{P(a)},
    \]
    i.e.\ $\|Q-P\|_1^2\le 2\,\mathrm{KL}(Q\|P)$, equivalently
    $\mathrm{TV}(Q,P)^2\le\mathrm{KL}(Q\|P)/2$ for $\mathrm{TV}=\tfrac12\|\cdot\|_1$. -/)]
theorem pinsker_fin {Q P : A → ℝ} (hQ : ∀ a, 0 ≤ Q a) (hP : ∀ a, 0 ≤ P a)
    (hQ1 : ∑ a, Q a = 1) (hP1 : ∑ a, P a = 1) (hac : ∀ a, P a = 0 → Q a = 0) :
    (∑ a, |Q a - P a|) ^ 2 ≤ 2 * ∑ a, Q a * Real.log (Q a / P a) := by
  /-- Step 1 (density ratio). Let $r(a)=Q(a)/P(a)\ge 0$, with $r(a)=0$ when $P(a)=0$. By
  absolute continuity, $Q(a)=P(a)r(a)$ for every $a$. Hence $|Q(a)-P(a)|=P(a)|r(a)-1|$ and,
  with $\varphi(x)=x\log x+1-x$,
  $P(a)\varphi(r(a))=Q(a)\log\frac{Q(a)}{P(a)}+P(a)-Q(a)$. -/
  have hr : ∀ a, 0 ≤ Q a / P a := fun a => div_nonneg (hQ a) (hP a)
  have hQP : ∀ a, P a * (Q a / P a) = Q a := by
    intro a
    by_cases h : P a = 0
    · rw [h, hac a h, zero_mul]
    · rw [mul_comm, div_mul_cancel₀ _ h]
  have habs : ∀ a, |Q a - P a| = P a * |Q a / P a - 1| := by
    intro a
    have e : Q a - P a = P a * (Q a / P a - 1) := by rw [mul_sub, hQP a, mul_one]
    rw [e, abs_mul, abs_of_nonneg (hP a)]
  have hkl : ∀ a, P a * klFun (Q a / P a) = Q a * Real.log (Q a / P a) + P a - Q a := by
    intro a
    rw [klFun_apply]
    calc P a * (Q a / P a * Real.log (Q a / P a) + 1 - Q a / P a)
        = P a * (Q a / P a) * Real.log (Q a / P a) + P a - P a * (Q a / P a) := by ring
      _ = Q a * Real.log (Q a / P a) + P a - Q a := by rw [hQP a]
  /-- Step 2 (Cauchy--Schwarz). By the scalar inequality
  $3(x-1)^2\le(4+2x)\varphi(x)$ at $x=r(a)$,
  $\bigl(P(a)|r(a)-1|\bigr)^2\le P(a)\frac{4+2r(a)}{3}\cdot P(a)\varphi(r(a))$, so the
  Cauchy--Schwarz inequality gives
  \[
    \Bigl(\sum_a P(a)|r(a)-1|\Bigr)^2
      \le\Bigl(\sum_a P(a)\frac{4+2r(a)}{3}\Bigr)\Bigl(\sum_a P(a)\varphi(r(a))\Bigr).
  \] -/
  have hCS : (∑ a, P a * |Q a / P a - 1|) ^ 2 ≤
      (∑ a, P a * ((4 + 2 * (Q a / P a)) / 3)) * ∑ a, P a * klFun (Q a / P a) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_
    · intro a _
      exact mul_nonneg (hP a) (div_nonneg (by linarith [hr a]) (by norm_num))
    · intro a _
      exact mul_nonneg (hP a) (klFun_nonneg (hr a))
    · intro a _
      have h := three_mul_sub_one_sq_le_klFun (hr a)
      have hP2 : 0 ≤ P a ^ 2 := sq_nonneg _
      calc (P a * |Q a / P a - 1|) ^ 2 = P a ^ 2 * (Q a / P a - 1) ^ 2 := by
            rw [mul_pow, sq_abs]
        _ ≤ P a ^ 2 * ((4 + 2 * (Q a / P a)) / 3 * klFun (Q a / P a)) := by
            refine mul_le_mul_of_nonneg_left ?_ hP2
            linarith
        _ = P a * ((4 + 2 * (Q a / P a)) / 3) * (P a * klFun (Q a / P a)) := by ring
  /-- Step 3 (the two sums). Since $\sum_a P(a)=\sum_a Q(a)=1$ and $P(a)r(a)=Q(a)$,
  $\sum_a P(a)\frac{4+2r(a)}{3}=\frac{4+2}{3}=2$ and
  $\sum_a P(a)\varphi(r(a))=\sum_a Q(a)\log\frac{Q(a)}{P(a)}+1-1$. -/
  have hsum1 : ∑ a, P a * ((4 + 2 * (Q a / P a)) / 3) = 2 := by
    have e : ∀ a, P a * ((4 + 2 * (Q a / P a)) / 3) = 4 / 3 * P a + 2 / 3 * Q a := by
      intro a
      calc P a * ((4 + 2 * (Q a / P a)) / 3)
          = 4 / 3 * P a + 2 / 3 * (P a * (Q a / P a)) := by ring
        _ = 4 / 3 * P a + 2 / 3 * Q a := by rw [hQP a]
    rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hP1, hQ1]
    norm_num
  have hsum2 : ∑ a, P a * klFun (Q a / P a) = ∑ a, Q a * Real.log (Q a / P a) := by
    rw [Finset.sum_congr rfl (fun a _ => hkl a), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hP1, hQ1]
    ring
  /-- Step 4 (conclusion). Combining the three steps,
  $\bigl(\sum_a|Q(a)-P(a)|\bigr)^2\le 2\sum_a Q(a)\log\frac{Q(a)}{P(a)}$. -/
  calc (∑ a, |Q a - P a|) ^ 2 = (∑ a, P a * |Q a / P a - 1|) ^ 2 := by
        rw [Finset.sum_congr rfl (fun a _ => habs a)]
    _ ≤ (∑ a, P a * ((4 + 2 * (Q a / P a)) / 3)) * ∑ a, P a * klFun (Q a / P a) := hCS
    _ = 2 * ∑ a, Q a * Real.log (Q a / P a) := by rw [hsum1, hsum2]

end LeanStatProve
