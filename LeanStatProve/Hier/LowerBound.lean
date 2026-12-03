import LeanStatProve.Hier.BudgetSeparation

/-!
# Actual sample thresholds and lower bounds

Explicit versions of the statements of the section *Actual sample threshold and lower bound*
of the revised theory.

* `tensor_success_le` (`thm:tensor-lower-bound`): for `K` gates with independent parameters
  and observations, every learner is right on all gates with probability at most the `K`-th
  power of the single-gate Bayes success; `tensor_success_attained` shows that the bound is
  the exact Bayes value.
* `tensor_success_le_exp` (`cor:tensor-exp`) and `tensor_samples_lower_bound`
  (`cor:tensor-samples`): the bound `(1 - r) ^ K ≤ exp (-K r)` and the resulting necessary
  number of samples when the single-gate Bayes error is at least `c N ^ (-κ)`.
* `matching_sufficient`, `matching_necessary`, `matching_order` (`thm:matching-order`),
  `matching_ratio`, `matching_threshold_ratio`: when the failure of a fixed procedure is
  bounded from both sides by `a W N ^ (-κ)`, its actual threshold is of order
  `(W / δ) ^ (1 / κ)`, and a ratio of weights becomes a ratio of actual thresholds.
* `flat_run_of_memo_reach` (`prop:simulation`): a flat prover with enough memory and budget
  replays every memoized proof, so there is no separation against unrestricted flat provers
  with unlimited budget; `cut_flat_run_length` and `cut_simulation_budget`: in the cut
  family every replay has at least `2 ^ d (ℓ + 1) - 1` actions, so the simulation does not
  remove the budget gap.

No new definition is introduced: all quantities are written inline.
-/

namespace LeanStatProve.Hier

open GoalSystem

/-! ### The tensorized essential-gate lower bound -/

section Tensor

variable {Θ D : Type*} [Fintype Θ] [Fintype D] [DecidableEq Θ]

@[blueprint "lem:tensor-success-sum"
  (statement := /-- Let $\Theta$ and $\mathcal D$ be finite sets, $w:\Theta\times\mathcal D\to
    \mathbb R$ and $f:\mathcal D^K\to\Theta^K$. Then
    \[
      \sum_{\theta\in\Theta^K}\sum_{d\in\mathcal D^K}\prod_{j=1}^K w(\theta_j,d_j)\,
        \mathbf 1[f(d)=\theta]
      =\sum_{d\in\mathcal D^K}\prod_{j=1}^K w(f(d)_j,d_j) .
    \] -/)]
theorem tensor_success_eq_sum (K : ℕ) (w : Θ → D → ℝ) (f : (Fin K → D) → (Fin K → Θ)) :
    ∑ θ : Fin K → Θ, ∑ d : Fin K → D,
        (∏ j, w (θ j) (d j)) * (if f d = θ then (1 : ℝ) else 0)
      = ∑ d : Fin K → D, ∏ j, w (f d j) (d j) := by
  /-- Exchange the two sums; for fixed $d$ only the term $\theta=f(d)$ survives. -/
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single (f d)]
  · rw [ite_eq_left rfl, mul_one]
  · intro θ _ hθ
    rw [ite_eq_right fun h => hθ h.symm, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable [Nonempty Θ]

@[blueprint "thm:tensor-lower-bound"
  (statement := /-- \emph{Tensorized essential-gate lower bound.} Let $\Theta$ (the parameters
    of a gate) and $\mathcal D$ (the observations of a gate) be finite sets,
    $\Theta\neq\emptyset$, and let $w:\Theta\times\mathcal D\to[0,\infty)$ be the joint weight
    of one gate, $w(\theta,d)=\pi(\theta)\,P(d\mid\theta)$. Consider $K$ gates with independent
    parameters and observations. Every learner $f:\mathcal D^K\to\Theta^K$, which sees all
    observations and has to output all parameters, is right on all gates with probability
    \[
      \sum_{\theta\in\Theta^K}\sum_{d\in\mathcal D^K}\prod_{j=1}^K w(\theta_j,d_j)\,
        \mathbf 1[f(d)=\theta]
      \le\Bigl(\sum_{d\in\mathcal D}\max_{\theta\in\Theta}w(\theta,d)\Bigr)^K .
    \]
    The base on the right-hand side is the Bayes success probability $1-r$ of a single gate.
    The inequality needs no normalization of $w$. -/)]
theorem tensor_success_le (K : ℕ) (w : Θ → D → ℝ) (hw : ∀ θ d, 0 ≤ w θ d)
    (f : (Fin K → D) → (Fin K → Θ)) :
    ∑ θ : Fin K → Θ, ∑ d : Fin K → D,
        (∏ j, w (θ j) (d j)) * (if f d = θ then (1 : ℝ) else 0)
      ≤ (∑ d : D, Finset.univ.sup' Finset.univ_nonempty (fun θ => w θ d)) ^ K := by
  /-- Step 1: for fixed observations $d$ only $\theta=f(d)$ contributes, so the left-hand
  side equals $\sum_{d}\prod_j w(f(d)_j,d_j)$. -/
  rw [tensor_success_eq_sum]
  /-- Step 2: bound every factor by the maximum over the parameter of its gate,
  $w(f(d)_j,d_j)\le\max_\theta w(\theta,d_j)$; the factors are nonnegative. -/
  have hle : ∀ d : Fin K → D, ∏ j, w (f d j) (d j)
      ≤ ∏ j, Finset.univ.sup' Finset.univ_nonempty (fun θ => w θ (d j)) := fun d =>
    Finset.prod_le_prod₀ (fun j _ => hw (f d j) (d j)) fun j _ =>
      Finset.le_sup' (fun θ => w θ (d j)) (Finset.mem_univ (f d j))
  /-- Step 3: the sum over $\mathcal D^K$ of a product over the coordinates is the $K$-th
  power of the sum over $\mathcal D$. -/
  calc ∑ d : Fin K → D, ∏ j, w (f d j) (d j)
      ≤ ∑ d : Fin K → D, ∏ j, Finset.univ.sup' Finset.univ_nonempty (fun θ => w θ (d j)) :=
        Finset.sum_le_sum fun d _ => hle d
    _ = (∑ d : D, Finset.univ.sup' Finset.univ_nonempty (fun θ => w θ d)) ^ K :=
        (Fintype.sum_pow
          (fun d : D => Finset.univ.sup' Finset.univ_nonempty (fun θ => w θ d)) K).symm

@[blueprint "lem:tensor-attained"
  (statement := /-- \emph{The tensorized bound is the Bayes value.} In the setting of the
    tensorized lower bound (no sign condition on $w$ is needed here), the learner that outputs
    for every gate a maximizer of $\theta\mapsto w(\theta,d_j)$ (the posterior mode of the
    gate) attains equality:
    \[
      \sum_{\theta\in\Theta^K}\sum_{d\in\mathcal D^K}\prod_{j=1}^K w(\theta_j,d_j)\,
        \mathbf 1[f(d)=\theta]
      =\Bigl(\sum_{d\in\mathcal D}\max_{\theta\in\Theta}w(\theta,d)\Bigr)^K .
    \] -/)]
theorem tensor_success_attained (K : ℕ) (w : Θ → D → ℝ) :
    ∃ f : (Fin K → D) → (Fin K → Θ),
      ∑ θ : Fin K → Θ, ∑ d : Fin K → D,
          (∏ j, w (θ j) (d j)) * (if f d = θ then (1 : ℝ) else 0)
        = (∑ d : D, Finset.univ.sup' Finset.univ_nonempty (fun θ => w θ d)) ^ K := by
  /-- Step 1: choose for every observation $d$ of one gate a maximizer $g(d)$ of
  $\theta\mapsto w(\theta,d)$. -/
  have hex : ∀ d : D, ∃ θ₀ : Θ,
      Finset.univ.sup' Finset.univ_nonempty (fun θ => w θ d) = w θ₀ d := fun d => by
    obtain ⟨θ₀, -, hθ₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun θ => w θ d)
    exact ⟨θ₀, hθ₀⟩
  choose g hg using hex
  /-- Step 2: for $f(d)_j:=g(d_j)$ the success probability is
  $\sum_d\prod_j\max_\theta w(\theta,d_j)$, which is the $K$-th power of the sum. -/
  refine ⟨fun d j => g (d j), ?_⟩
  rw [tensor_success_eq_sum, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun d _ => Finset.prod_congr rfl fun j _ => ?_
  exact (hg (d j)).symm

@[blueprint "cor:tensor-exp"
  (statement := /-- In the setting of the tensorized lower bound, assume that the single-gate
    Bayes success satisfies $\sum_{d}\max_{\theta}w(\theta,d)\le 1-r$, i.e.\ the single-gate
    Bayes error is at least $r$. Then every learner is right on all $K$ gates with
    probability at most $(1-r)^K$, and $(1-r)^K\le e^{-Kr}$. (Necessarily $r\le 1$, because
    the single-gate Bayes success is nonnegative.) -/)]
theorem tensor_success_le_exp (K : ℕ) (w : Θ → D → ℝ) (hw : ∀ θ d, 0 ≤ w θ d)
    (f : (Fin K → D) → (Fin K → Θ)) {r : ℝ}
    (hs : (∑ d : D, Finset.univ.sup' Finset.univ_nonempty (fun θ => w θ d)) ≤ 1 - r) :
    ∑ θ : Fin K → Θ, ∑ d : Fin K → D,
        (∏ j, w (θ j) (d j)) * (if f d = θ then (1 : ℝ) else 0) ≤ (1 - r) ^ K ∧
      (1 - r) ^ K ≤ Real.exp (-((K : ℝ) * r)) := by
  /-- Step 1: the single-gate Bayes success $s$ is nonnegative, hence $0\le s\le 1-r$. -/
  have hs0 : 0 ≤ ∑ d : D, Finset.univ.sup' Finset.univ_nonempty (fun θ => w θ d) :=
    Finset.sum_nonneg fun d _ => le_trans (hw (Classical.arbitrary Θ) d)
      (Finset.le_sup' (fun θ => w θ d) (Finset.mem_univ (Classical.arbitrary Θ)))
  have hr : 0 ≤ 1 - r := le_trans hs0 hs
  /-- Step 2: by the tensorized lower bound the success probability is at most
  $s^K\le(1-r)^K$. -/
  refine ⟨le_trans (tensor_success_le K w hw f) (pow_le_pow_left₀ hs0 hs K), ?_⟩
  /-- Step 3: $0\le 1-r\le e^{-r}$, hence $(1-r)^K\le(e^{-r})^K=e^{-Kr}$. -/
  calc (1 - r) ^ K ≤ Real.exp (-r) ^ K :=
        pow_le_pow_left₀ hr (Real.one_sub_le_exp_neg r) K
    _ = Real.exp (-((K : ℝ) * r)) := by
        rw [← Real.exp_nat_mul, mul_neg]

end Tensor

/-! ### Solving a power law for the number of samples -/

@[blueprint "lem:power-law-solve-lower"
  (statement := /-- Let $B\ge 0$, $\Lambda>0$, $\kappa>0$ and $N>0$. If
    $B\,N^{-\kappa}\le\Lambda$ then $N\ge(B/\Lambda)^{1/\kappa}$. -/)]
theorem rpow_inv_le_of_mul_rpow_neg_le {B Λ κ N : ℝ} (hB : 0 ≤ B) (hΛ : 0 < Λ) (hκ : 0 < κ)
    (hN : 0 < N) (h : B * N ^ (-κ) ≤ Λ) : (B / Λ) ^ (1 / κ) ≤ N := by
  have hNκ : 0 < N ^ κ := Real.rpow_pos_of_pos hN κ
  /-- Step 1: multiply by $N^\kappa>0$ and divide by $\Lambda>0$:
  $B/\Lambda\le N^\kappa$. -/
  have h1 : B / Λ ≤ N ^ κ := by
    rw [Real.rpow_neg hN.le] at h
    have h2 := mul_le_mul_of_nonneg_right h hNκ.le
    rw [mul_assoc, inv_mul_cancel₀ hNκ.ne', mul_one] at h2
    rw [div_le_iff₀ hΛ, mul_comm]
    exact h2
  /-- Step 2: raise to the power $1/\kappa>0$, which is monotone on $[0,\infty)$, and use
  $(N^\kappa)^{1/\kappa}=N$. -/
  calc (B / Λ) ^ (1 / κ) ≤ (N ^ κ) ^ (1 / κ) :=
        Real.rpow_le_rpow (div_nonneg hB hΛ.le) h1 (one_div_pos.2 hκ).le
    _ = N := by rw [← Real.rpow_mul hN.le, mul_one_div_cancel hκ.ne', Real.rpow_one]

@[blueprint "lem:power-law-solve-upper"
  (statement := /-- Let $B>0$, $\delta>0$ and $\kappa>0$. If $N\ge(B/\delta)^{1/\kappa}$
    then $N>0$ and $B\,N^{-\kappa}\le\delta$. -/)]
theorem mul_rpow_neg_le_of_rpow_inv_le {B δ κ N : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hκ : 0 < κ)
    (h : (B / δ) ^ (1 / κ) ≤ N) : 0 < N ∧ B * N ^ (-κ) ≤ δ := by
  have hBδ : 0 < B / δ := div_pos hB hδ
  have hT : 0 < (B / δ) ^ (1 / κ) := Real.rpow_pos_of_pos hBδ _
  have hN : 0 < N := lt_of_lt_of_le hT h
  have hNκ : 0 < N ^ κ := Real.rpow_pos_of_pos hN κ
  /-- Step 1: raise the hypothesis to the power $\kappa>0$: $B/\delta\le N^\kappa$. -/
  have h1 : B / δ ≤ N ^ κ := by
    calc B / δ = ((B / δ) ^ (1 / κ)) ^ κ := by
          rw [← Real.rpow_mul hBδ.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
      _ ≤ N ^ κ := Real.rpow_le_rpow hT.le h hκ.le
  /-- Step 2: multiply by $\delta>0$ and divide by $N^\kappa>0$. -/
  have h2 : B ≤ N ^ κ * δ := (div_le_iff₀ hδ).1 h1
  refine ⟨hN, ?_⟩
  rw [Real.rpow_neg hN.le, ← div_eq_mul_inv, div_le_iff₀ hNκ, mul_comm]
  exact h2

/-! ### The necessary number of samples in the tensorized family -/

@[blueprint "lem:samples-of-exp-bound"
  (statement := /-- Let $0<\delta<1$, $c>0$, $\kappa>0$, $N>0$ and $K\in\mathbb N$. If a
    success probability $P$ satisfies $1-\delta\le P\le\exp(-K\,c\,N^{-\kappa})$, then
    $K\,c\,N^{-\kappa}\le-\log(1-\delta)$ and
    \[
      N\ge\Bigl(\frac{c\,K}{-\log(1-\delta)}\Bigr)^{1/\kappa} .
    \] -/)]
theorem samples_ge_of_success_le_exp {P δ c κ N : ℝ} {K : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hc : 0 < c) (hκ : 0 < κ) (hN : 0 < N) (hP : 1 - δ ≤ P)
    (hexp : P ≤ Real.exp (-((K : ℝ) * (c * N ^ (-κ))))) :
    (K : ℝ) * c * N ^ (-κ) ≤ -Real.log (1 - δ) ∧
      (c * K / (-Real.log (1 - δ))) ^ (1 / κ) ≤ N := by
  have h1δ : 0 < 1 - δ := by linarith
  /-- Step 1: take logarithms in $1-\delta\le\exp(-K\,c\,N^{-\kappa})$. -/
  have hlog : Real.log (1 - δ) ≤ -((K : ℝ) * (c * N ^ (-κ))) := by
    have h := Real.log_le_log h1δ (hP.trans hexp)
    rwa [Real.log_exp] at h
  have hmain : (K : ℝ) * c * N ^ (-κ) ≤ -Real.log (1 - δ) := by
    rw [mul_assoc]
    linarith
  /-- Step 2: $\Lambda:=-\log(1-\delta)>0$ because $0<1-\delta<1$; solve
  $c\,K\,N^{-\kappa}\le\Lambda$ for $N$. -/
  have hΛ : 0 < -Real.log (1 - δ) := by
    have h := Real.log_neg h1δ (by linarith : 1 - δ < 1)
    linarith
  refine ⟨hmain, ?_⟩
  refine rpow_inv_le_of_mul_rpow_neg_le (mul_nonneg hc.le (Nat.cast_nonneg K)) hΛ hκ hN ?_
  rw [mul_comm c (K : ℝ)]
  exact hmain

@[blueprint "cor:tensor-samples"
  (statement := /-- \emph{Necessary number of samples.} In the setting of the tensorized
    lower bound, let $0<\delta<1$, $c>0$, $\kappa>0$ and $N>0$, and assume that the
    single-gate Bayes error after $N$ samples is at least $c\,N^{-\kappa}$, i.e.\
    $\sum_d\max_\theta w(\theta,d)\le 1-c\,N^{-\kappa}$. If some learner is right on all $K$
    gates with probability at least $1-\delta$, then
    $K\,c\,N^{-\kappa}\le-\log(1-\delta)$, hence
    \[
      N\ge\Bigl(\frac{c\,K}{-\log(1-\delta)}\Bigr)^{1/\kappa} .
    \] -/)]
theorem tensor_samples_lower_bound {Θ D : Type*} [Fintype Θ] [Fintype D] [DecidableEq Θ]
    [Nonempty Θ] (K : ℕ) (w : Θ → D → ℝ) (hw : ∀ θ d, 0 ≤ w θ d)
    (f : (Fin K → D) → (Fin K → Θ)) {δ c κ N : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c)
    (hκ : 0 < κ) (hN : 0 < N)
    (hs : (∑ d : D, Finset.univ.sup' Finset.univ_nonempty (fun θ => w θ d))
      ≤ 1 - c * N ^ (-κ))
    (hsucc : 1 - δ ≤ ∑ θ : Fin K → Θ, ∑ d : Fin K → D,
      (∏ j, w (θ j) (d j)) * (if f d = θ then (1 : ℝ) else 0)) :
    (K : ℝ) * c * N ^ (-κ) ≤ -Real.log (1 - δ) ∧
      (c * K / (-Real.log (1 - δ))) ^ (1 / κ) ≤ N := by
  /-- Step 1: by the tensorized lower bound with $r=c\,N^{-\kappa}$ the success probability
  is at most $\exp(-K\,c\,N^{-\kappa})$. -/
  obtain ⟨h1, h2⟩ := tensor_success_le_exp K w hw f hs
  /-- Step 2: compare with the lower bound $1-\delta$ and solve for $N$. -/
  exact samples_ge_of_success_le_exp hδ0 hδ1 hc hκ hN hsucc (h1.trans h2)

/-! ### Conditional matching of the thresholds -/

@[blueprint "lem:matching-sufficient"
  (statement := /-- \emph{Sufficiency.} Let $W>0$, $\kappa>0$, $\overline a>0$ and
    $\delta>0$. If the failure of a procedure trained on $N$ traces satisfies
    $\mathrm{fail}(N)\le\overline a\,W\,N^{-\kappa}$ and
    $N\ge(\overline a\,W/\delta)^{1/\kappa}$, then $\mathrm{fail}(N)\le\delta$. -/)]
theorem matching_sufficient {fail : ℝ → ℝ} {W κ aU δ N : ℝ} (hW : 0 < W) (hκ : 0 < κ)
    (haU : 0 < aU) (hδ : 0 < δ) (hup : fail N ≤ aU * W * N ^ (-κ))
    (hN : (aU * W / δ) ^ (1 / κ) ≤ N) : fail N ≤ δ :=
  hup.trans (mul_rpow_neg_le_of_rpow_inv_le (mul_pos haU hW) hδ hκ hN).2

@[blueprint "lem:matching-necessary"
  (statement := /-- \emph{Necessity.} Let $W>0$, $\kappa>0$, $\underline a>0$, $\delta>0$ and
    $N>0$. If the failure of a procedure trained on $N$ traces satisfies
    $\underline a\,W\,N^{-\kappa}\le\mathrm{fail}(N)$ and $\mathrm{fail}(N)\le\delta$, then
    $N\ge(\underline a\,W/\delta)^{1/\kappa}$. -/)]
theorem matching_necessary {fail : ℝ → ℝ} {W κ aL δ N : ℝ} (hW : 0 < W) (hκ : 0 < κ)
    (haL : 0 < aL) (hδ : 0 < δ) (hN : 0 < N) (hlow : aL * W * N ^ (-κ) ≤ fail N)
    (hfail : fail N ≤ δ) : (aL * W / δ) ^ (1 / κ) ≤ N :=
  rpow_inv_le_of_mul_rpow_neg_le (mul_pos haL hW).le hδ hκ hN (hlow.trans hfail)

@[blueprint "thm:matching-order"
  (statement := /-- \emph{Conditional matching order.} Let $W>0$, $\kappa>0$,
    $0<\underline a\le\overline a$ and $\delta>0$, and assume the two-sided bound
    $\underline a\,W\,N^{-\kappa}\le\mathrm{fail}(N)\le\overline a\,W\,N^{-\kappa}$ for all
    $N>0$ on the failure of a fixed procedure trained on $N$ traces. Then the actual
    threshold $N^\star(\delta):=\inf\{N>0:\mathrm{fail}(N)\le\delta\}$ satisfies
    \[
      \Bigl(\frac{\underline a\,W}{\delta}\Bigr)^{1/\kappa}\le N^\star(\delta)
        \le\Bigl(\frac{\overline a\,W}{\delta}\Bigr)^{1/\kappa} ,
    \]
    i.e.\ $N^\star(\delta)\asymp(W/\delta)^{1/\kappa}$. This is a statement about a fixed
    procedure, not a minimax bound. -/)]
theorem matching_order {fail : ℝ → ℝ} {W κ aL aU δ : ℝ} (hW : 0 < W) (hκ : 0 < κ)
    (haL : 0 < aL) (haLU : aL ≤ aU) (hδ : 0 < δ)
    (hlow : ∀ N, 0 < N → aL * W * N ^ (-κ) ≤ fail N)
    (hup : ∀ N, 0 < N → fail N ≤ aU * W * N ^ (-κ)) :
    (aL * W / δ) ^ (1 / κ) ≤ sInf {N : ℝ | 0 < N ∧ fail N ≤ δ} ∧
      sInf {N : ℝ | 0 < N ∧ fail N ≤ δ} ≤ (aU * W / δ) ^ (1 / κ) := by
  have haU : 0 < aU := lt_of_lt_of_le haL haLU
  /-- Step 1 (upper bound): $N=(\overline a\,W/\delta)^{1/\kappa}$ is positive and achieves
  failure at most $\delta$, so it belongs to the set whose infimum is $N^\star(\delta)$. -/
  have hmem : (aU * W / δ) ^ (1 / κ) ∈ {N : ℝ | 0 < N ∧ fail N ≤ δ} := by
    have hpos : 0 < (aU * W / δ) ^ (1 / κ) :=
      Real.rpow_pos_of_pos (div_pos (mul_pos haU hW) hδ) _
    exact ⟨hpos, matching_sufficient hW hκ haU hδ (hup _ hpos) le_rfl⟩
  /-- Step 2 (lower bound): every $N>0$ with $\mathrm{fail}(N)\le\delta$ is at least
  $(\underline a\,W/\delta)^{1/\kappa}$. -/
  have hlb : ∀ N ∈ {N : ℝ | 0 < N ∧ fail N ≤ δ}, (aL * W / δ) ^ (1 / κ) ≤ N := by
    rintro N ⟨hN, hf⟩
    exact matching_necessary hW hκ haL hδ hN (hlow N hN) hf
  /-- Step 3: the set is nonempty and bounded below, so its infimum lies between the two
  bounds. -/
  exact ⟨le_csInf ⟨_, hmem⟩ hlb, csInf_le ⟨_, fun N hN => hlb N hN⟩ hmem⟩

@[blueprint "cor:matching-ratio"
  (statement := /-- \emph{From a ratio of weights to a ratio of sample sizes.} Let
    $W_f,W_h>0$, $\kappa>0$, $0<\underline a\le\overline a$ and $\delta>0$. Let $f$ be a
    procedure whose failure is bounded from below,
    $\underline a\,W_f\,N^{-\kappa}\le\mathrm{fail}_f(N)$, and $h$ a procedure whose failure
    is bounded from above, $\mathrm{fail}_h(N)\le\overline a\,W_h\,N^{-\kappa}$, for all
    $N>0$. Put $N_h:=(\overline a\,W_h/\delta)^{1/\kappa}$. Then
    $\mathrm{fail}_h(N_h)\le\delta$, and every sample size $N_f>0$ at which $f$ achieves
    $\mathrm{fail}_f(N_f)\le\delta$ satisfies
    \[
      \frac{N_f}{N_h}
        \ge\Bigl(\frac{\underline a}{\overline a}\cdot\frac{W_f}{W_h}\Bigr)^{1/\kappa} .
    \]
    Thus a ratio of weights becomes a ratio of actual sample sizes once a lower bound on
    the failure of $f$ is available. -/)]
theorem matching_ratio {failF failH : ℝ → ℝ} {Wf Wh κ aL aU δ Nf : ℝ} (hWf : 0 < Wf)
    (hWh : 0 < Wh) (hκ : 0 < κ) (haL : 0 < aL) (haLU : aL ≤ aU) (hδ : 0 < δ)
    (hlowF : ∀ N, 0 < N → aL * Wf * N ^ (-κ) ≤ failF N)
    (hupH : ∀ N, 0 < N → failH N ≤ aU * Wh * N ^ (-κ))
    (hNf : 0 < Nf) (hf : failF Nf ≤ δ) :
    failH ((aU * Wh / δ) ^ (1 / κ)) ≤ δ ∧
      (aL / aU * (Wf / Wh)) ^ (1 / κ) ≤ Nf / (aU * Wh / δ) ^ (1 / κ) := by
  have haU : 0 < aU := lt_of_lt_of_le haL haLU
  have hBh : 0 < aU * Wh / δ := div_pos (mul_pos haU hWh) hδ
  have hNh : 0 < (aU * Wh / δ) ^ (1 / κ) := Real.rpow_pos_of_pos hBh _
  /-- Step 1: $N_h$ is sufficient for $h$ by the upper bound on its failure. -/
  refine ⟨matching_sufficient hWh hκ haU hδ (hupH _ hNh) le_rfl, ?_⟩
  /-- Step 2: $N_f\ge(\underline a\,W_f/\delta)^{1/\kappa}$ by the lower bound on the
  failure of $f$. -/
  have hNf' : (aL * Wf / δ) ^ (1 / κ) ≤ Nf :=
    matching_necessary hWf hκ haL hδ hNf (hlowF Nf hNf) hf
  /-- Step 3: divide by $N_h>0$ and merge the powers:
  $\frac{\underline a}{\overline a}\frac{W_f}{W_h}\cdot\frac{\overline a W_h}{\delta}
    =\frac{\underline a W_f}{\delta}$. -/
  have hρ : 0 ≤ aL / aU * (Wf / Wh) := (mul_pos (div_pos haL haU) (div_pos hWf hWh)).le
  rw [le_div_iff₀ hNh]
  calc (aL / aU * (Wf / Wh)) ^ (1 / κ) * (aU * Wh / δ) ^ (1 / κ)
      = (aL / aU * (Wf / Wh) * (aU * Wh / δ)) ^ (1 / κ) := (Real.mul_rpow hρ hBh.le).symm
    _ = (aL * Wf / δ) ^ (1 / κ) := by
        congr 1
        field_simp
    _ ≤ Nf := hNf'

@[blueprint "cor:matching-threshold-ratio"
  (statement := /-- \emph{Ratio of the actual thresholds.} Let $W_f,W_h>0$, $\kappa>0$,
    $0<\underline a\le\overline a$ and $\delta>0$, and assume for both procedures
    $j\in\{f,h\}$ the two-sided bounds
    $\underline a\,W_j\,N^{-\kappa}\le\mathrm{fail}_j(N)\le\overline a\,W_j\,N^{-\kappa}$ for
    all $N>0$. Then the actual thresholds
    $N_j^\star(\delta):=\inf\{N>0:\mathrm{fail}_j(N)\le\delta\}$ satisfy
    \[
      \frac{N_f^\star(\delta)}{N_h^\star(\delta)}
        \ge\Bigl(\frac{\underline a}{\overline a}\cdot\frac{W_f}{W_h}\Bigr)^{1/\kappa} .
    \] -/)]
theorem matching_threshold_ratio {failF failH : ℝ → ℝ} {Wf Wh κ aL aU δ : ℝ} (hWf : 0 < Wf)
    (hWh : 0 < Wh) (hκ : 0 < κ) (haL : 0 < aL) (haLU : aL ≤ aU) (hδ : 0 < δ)
    (hlowF : ∀ N, 0 < N → aL * Wf * N ^ (-κ) ≤ failF N)
    (hupF : ∀ N, 0 < N → failF N ≤ aU * Wf * N ^ (-κ))
    (hlowH : ∀ N, 0 < N → aL * Wh * N ^ (-κ) ≤ failH N)
    (hupH : ∀ N, 0 < N → failH N ≤ aU * Wh * N ^ (-κ)) :
    (aL / aU * (Wf / Wh)) ^ (1 / κ)
      ≤ sInf {N : ℝ | 0 < N ∧ failF N ≤ δ} / sInf {N : ℝ | 0 < N ∧ failH N ≤ δ} := by
  have haU : 0 < aU := lt_of_lt_of_le haL haLU
  /-- Step 1: by the conditional matching order,
  $N_f^\star\ge(\underline a W_f/\delta)^{1/\kappa}$ and
  $0<(\underline a W_h/\delta)^{1/\kappa}\le N_h^\star\le(\overline a W_h/\delta)^{1/\kappa}$. -/
  have hF := (matching_order hWf hκ haL haLU hδ hlowF hupF).1
  obtain ⟨hH1, hH2⟩ := matching_order hWh hκ haL haLU hδ hlowH hupH
  have hBh : 0 < aU * Wh / δ := div_pos (mul_pos haU hWh) hδ
  have hposH : 0 < sInf {N : ℝ | 0 < N ∧ failH N ≤ δ} :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos (mul_pos haL hWh) hδ) _) hH1
  have hρ : 0 ≤ aL / aU * (Wf / Wh) := (mul_pos (div_pos haL haU) (div_pos hWf hWh)).le
  have hρpow : 0 ≤ (aL / aU * (Wf / Wh)) ^ (1 / κ) := Real.rpow_nonneg hρ _
  /-- Step 2: multiply out the positive denominator and merge the powers as in the
  previous corollary. -/
  rw [le_div_iff₀ hposH]
  calc (aL / aU * (Wf / Wh)) ^ (1 / κ) * sInf {N : ℝ | 0 < N ∧ failH N ≤ δ}
      ≤ (aL / aU * (Wf / Wh)) ^ (1 / κ) * (aU * Wh / δ) ^ (1 / κ) :=
        mul_le_mul_of_nonneg_left hH2 hρpow
    _ = (aL / aU * (Wf / Wh) * (aU * Wh / δ)) ^ (1 / κ) := (Real.mul_rpow hρ hBh.le).symm
    _ = (aL * Wf / δ) ^ (1 / κ) := by
        congr 1
        field_simp
    _ ≤ sInf {N : ℝ | 0 < N ∧ failF N ≤ δ} := hF

/-! ### Simulation by an unrestricted flat prover -/

@[blueprint "prop:simulation"
  (statement := /-- \emph{Simulation obstruction.} If the memoized system proves the stack of
    goals $g_1,\dots,g_n$ from the empty memo table within $t$ steps, then there is a finite
    sequence of flat actions $a_1,\dots,a_k$ whose execution from the stack $g_1,\dots,g_n$
    in the flat system ends in the empty stack. Hence a flat prover with enough internal
    memory and enough budget can replay the unfolded proof: there is no separation against
    unrestricted flat provers with unlimited budget. -/)]
theorem flat_run_of_memo_reach {G A : Type*} [DecidableEq G] (Γ : GoalSystem G A) {t : ℕ}
    {gs : List G} (h : Γ.memo.Reach t (some (gs.map Item.goal, ∅))) :
    ∃ as : List A, Γ.flat.run (some gs) as = some [] := by
  /-- Step 1: by unfolding soundness the stack is provable in the flat system with some
  budget $t'$. -/
  obtain ⟨t', ht'⟩ := flat_provable_of_memo_reach Γ h
  /-- Step 2: budgeted provability is witnessed by a sequence of at most $t'$ actions that
  leads to a solved state, and the only solved state of the flat system is the empty
  stack. -/
  obtain ⟨as, -, hrun⟩ := (Γ.flat.reach_iff_exists_run t' (some gs)).1 ht'
  exact ⟨as, hrun⟩

@[blueprint "lem:cut-flat-run-length"
  (statement := /-- \emph{Every flat replay in the cut family is long.} If a sequence of flat
    actions $a_1,\dots,a_k$ leads from the one-goal stack $B^{(d)}$ to the empty stack in the
    flat system of the cut-elimination example (chain with $\ell$ links), then
    $k\ge 2^d(\ell+1)-1$. -/)]
theorem cut_flat_run_length (ℓ' d : ℕ) (as : List CutAct)
    (h : cutSystem.flat.run (some [conjPow ℓ' d]) as = some []) :
    2 ^ d * (ℓ' + 2) ≤ as.length + 1 := by
  /-- Step 1: the sequence witnesses provability of $B^{(d)}$ within $k$ steps. -/
  have hreach : cutSystem.flat.Reach as.length (some [conjPow ℓ' d]) :=
    (cutSystem.flat.reach_iff_exists_run as.length _).2 ⟨as, le_rfl, h⟩
  /-- Step 2: in the flat system of the cut family this means
  $\mathrm{cost}(B^{(d)})\le k$, and $\mathrm{cost}(B^{(d)})+1=2^d(\ell+1)$. -/
  rw [cut_flat_reach_iff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] at hreach
  have hc := cost_conjPow ℓ' d
  omega

@[blueprint "thm:simulation-budget"
  (statement := /-- \emph{The simulation removes the sample gap but not the budget gap.} In
    the cut-elimination example the memoized proof of $B^{(d)}$ with $\ell+2d$ steps can be
    replayed by a sequence of flat actions, but every sequence of flat actions that proves
    $B^{(d)}$ has at least $2^d(\ell+1)-1$ actions. -/)]
theorem cut_simulation_budget (ℓ' d : ℕ) :
    cutSystem.memo.Reach (ℓ' + 1 + 2 * d) (some ([Item.goal (conjPow ℓ' d)], ∅)) ∧
      (∃ as : List CutAct, cutSystem.flat.run (some [conjPow ℓ' d]) as = some []) ∧
      ∀ as : List CutAct, cutSystem.flat.run (some [conjPow ℓ' d]) as = some [] →
        2 ^ d * (ℓ' + 2) ≤ as.length + 1 := by
  /-- The memoized proof is the DAG-like proof of the cut family; its replay exists by the
  simulation, and its length is bounded from below by the previous lemma. -/
  have hmemo := cut_memo_reach ℓ' d
  exact ⟨hmemo, flat_run_of_memo_reach cutSystem (gs := [conjPow ℓ' d]) hmemo,
    fun as h => cut_flat_run_length ℓ' d as h⟩

end LeanStatProve.Hier
