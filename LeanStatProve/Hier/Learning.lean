import LeanStatProve.Hier.Setting.Decision
import LeanStatProve.ToMathlib.HoeffdingAverage
import LeanStatProve.ToMathlib.Pinsker

/-!
# Learning rates of log-loss ERM for finite policy classes

The paper states the learning rates of log-loss ERM (`thm:flat-geom-neurips`,
`thm:hier-geom-neurips`, `thm:graph-pred-neurips`, `prop:geom-random-denom`) with `O(·)`
notation and a sketched proof. This file gives explicit versions for finite hypothesis
classes, with all constants.

Two observations simplify the argument of the paper.

* The denominator `∑ n, L n` of the occurrence-weighted empirical risk does not depend on
  the policy. Hence an approximate minimizer of the ratio is an approximate minimizer of the
  trace-level total log-loss (`approxMin_const_mul_iff`, `approxMin_div_iff`), and no
  concentration of the denominator is needed (`erm_excess_risk_le_finite_ratio`).
* Traces are i.i.d., so ordinary uniform convergence over the trace-level losses suffices
  (`uniform_deviation_finite`); no sequential complexity is needed.

## Main statements

* `erm_risk_le`: the deterministic ERM inequality.
* `uniform_deviation_finite`: Hoeffding and a union bound over a finite class.
* `erm_excess_risk_le_finite`: with probability at least `1 - α`, every approximate
  empirical risk minimizer has excess risk at most
  `2 * b * √(log (2 * |H| / α) / (2 * N)) + ξ`.
* `logLossRisk_eq_teacherEntropy_add_imitationError`: `R(π) = H̄ + e(π)`, so that an excess
  log-loss is an excess imitation error (`logLossRisk_sub_logLossRisk`), and
  `erm_imitationError_le_finite`: the resulting rate for the imitation error.
* `posterior_mismatch_fin`, `graph_posterior_mismatch`: the posterior-mismatch lemmas, and
  `graph_posterior_mismatch_observed`: the mismatch vanishes for observed graph labels.

The bad events are sets of samples defined by an existential quantifier over the tolerance
and over the selected hypothesis, so no measurability of the selection is needed.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LeanStatProve.Hier

/-! ## Deterministic part -/

section ERM

variable {H : Type*}

@[blueprint "lem:erm"
  (statement := /-- \emph{ERM inequality.} Let $R,\widehat R:\mathcal H\to\mathbb R$ be
    functions on an arbitrary set with $|\widehat R(h)-R(h)|\le t$ for all $h$, and let
    $\hat h$ be a $\xi$-approximate minimizer of $\widehat R$, i.e.\
    $\widehat R(\hat h)\le\widehat R(h)+\xi$ for all $h$. Then
    \[
      R(\hat h)\le R(h)+2t+\xi\qquad\text{for all }h\in\mathcal H .
    \] -/)]
theorem erm_risk_le {R Rhat : H → ℝ} {t ξ : ℝ} {hhat : H} (hdev : ∀ h, |Rhat h - R h| ≤ t)
    (hmin : ∀ h, Rhat hhat ≤ Rhat h + ξ) (h : H) : R hhat ≤ R h + 2 * t + ξ := by
  /-- $R(\hat h)\le\widehat R(\hat h)+t\le\widehat R(h)+\xi+t\le R(h)+2t+\xi$, by the
  deviation bound at $\hat h$, approximate minimality, and the deviation bound at $h$. -/
  have h1 := abs_le.1 (hdev hhat)
  have h2 := abs_le.1 (hdev h)
  have h3 := hmin h
  linarith [h1.1, h2.2]

@[blueprint "lem:erm-scale"
  (statement := /-- \emph{Scale invariance of approximate minimizers.} Let $c>0$. Then
    $\hat h$ is a $\xi$-approximate minimizer of $h\mapsto c\,F(h)$ if and only if it is a
    $(\xi/c)$-approximate minimizer of $F$. In particular the minimizers of the
    occurrence-weighted empirical risk
    $\widehat R_N(\pi)=\sum_n A_\pi(Z_n)\big/\sum_n L_n$ are the minimizers of the
    trace-level total loss $\sum_n A_\pi(Z_n)$: the denominator does not depend on $\pi$. -/)]
theorem approxMin_const_mul_iff {F : H → ℝ} {c ξ : ℝ} (hc : 0 < c) {hhat : H} :
    (∀ h, c * F hhat ≤ c * F h + ξ) ↔ ∀ h, F hhat ≤ F h + ξ / c := by
  have key : ∀ h, c * (F h + ξ / c) = c * F h + ξ := fun h => by
    field_simp
  constructor
  · intro hmin h
    have h1 : c * F hhat ≤ c * (F h + ξ / c) := by
      rw [key h]
      exact hmin h
    exact le_of_mul_le_mul_left h1 hc
  · intro hmin h
    rw [← key h]
    exact mul_le_mul_of_nonneg_left (hmin h) hc.le

@[blueprint "lem:erm-ratio"
  (statement := /-- \emph{Approximate minimizers of a ratio with a common denominator.} Let
    $d>0$. Then $\hat h$ is a $\xi$-approximate minimizer of $h\mapsto F(h)/d$ if and only
    if it is a $(\xi d)$-approximate minimizer of $F$. -/)]
theorem approxMin_div_iff {F : H → ℝ} {d ξ : ℝ} (hd : 0 < d) {hhat : H} :
    (∀ h, F hhat / d ≤ F h / d + ξ) ↔ ∀ h, F hhat ≤ F h + ξ * d := by
  refine forall_congr' fun h => ?_
  have key : (F h / d + ξ) * d = F h + ξ * d := by
    field_simp
  rw [div_le_iff₀ hd, key]

end ERM

/-! ## Uniform deviations and the learning rate of ERM -/

section Finite

variable {Ω : Type*} [MeasurableSpace Ω] {H : Type*} [Fintype H]

@[blueprint "thm:uniform-deviation-finite"
  (statement := /-- \emph{Uniform deviation for a finite class.} Let $(\Omega,P)$ be a
    probability space, $\mathcal H$ a finite set and $\ell_h:\Omega\to\mathbb R$
    ($h\in\mathcal H$) measurable losses with values in $[0,b]$ almost surely, $b>0$. Let
    $Z_1,\dots,Z_N$ be i.i.d.\ from $P$. Then for every $t\ge 0$,
    \[
      \mathbb P\Bigl(\exists h\in\mathcal H:\
        \Bigl|\frac1N\sum_{n=1}^N\ell_h(Z_n)-\mathbb E\,\ell_h(Z)\Bigr|>t\Bigr)
      \le 2\,|\mathcal H|\,\exp\Bigl(-\frac{2Nt^2}{b^2}\Bigr).
    \] -/)]
theorem uniform_deviation_finite (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} {b : ℝ}
    (hb : 0 < b) {ℓ : H → Ω → ℝ} (hℓm : ∀ h, AEMeasurable (ℓ h) P)
    (hℓ : ∀ h, ∀ᵐ x ∂P, ℓ h x ∈ Icc (0 : ℝ) b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ h, t < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|}
      ≤ 2 * Fintype.card H * Real.exp (-2 * N * t ^ 2 / b ^ 2) := by
  /-- Step 1 (one hypothesis). Fix $h$. Under the product measure the variables
  $\ell_h(Z_n)/b$ are independent, $[0,1]$-valued, with common mean
  $\mathbb E\,\ell_h(Z)/b$, so Hoeffding's inequality for averages with $\alpha=t/b$ gives
  $\mathbb P(|\frac1N\sum_n\ell_h(Z_n)-\mathbb E\,\ell_h(Z)|>t)\le 2e^{-2Nt^2/b^2}$. (For
  $t=0$ the right-hand side is $2\ge 1$.) -/
  have hone : ∀ h, (Measure.pi fun _ : Fin N => P).real
      {ω | t < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|}
        ≤ 2 * Real.exp (-2 * N * t ^ 2 / b ^ 2) := by
    intro h
    rcases ht.eq_or_lt with ht0 | htpos
    · rw [← ht0]
      calc (Measure.pi fun _ : Fin N => P).real
            {ω | (0 : ℝ) < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|}
          ≤ 1 := measureReal_le_one
        _ ≤ 2 * Real.exp (-2 * N * (0 : ℝ) ^ 2 / b ^ 2) := by norm_num
    have hdm : AEMeasurable (fun x => ℓ h x / b) P := (hℓm h).div_const b
    have hindep : iIndepFun (fun (n : Fin N) (ω : Fin N → Ω) => ℓ h (ω n) / b)
        (Measure.pi fun _ : Fin N => P) :=
      iIndepFun_pi (X := fun (_ : Fin N) (x : Ω) => ℓ h x / b) fun _ => hdm
    have hmeas : ∀ n : Fin N, AEMeasurable (fun ω : Fin N → Ω => ℓ h (ω n) / b)
        (Measure.pi fun _ : Fin N => P) := fun n =>
      hdm.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin N => P) n).quasiMeasurePreserving
    have hrange : ∀ n : Fin N, ∀ᵐ ω ∂(Measure.pi fun _ : Fin N => P),
        ℓ h (ω n) / b ∈ Icc (0 : ℝ) 1 := fun n => by
      have hae := (measurePreserving_eval (fun _ : Fin N => P) n).quasiMeasurePreserving.ae
        (hℓ h)
      filter_upwards [hae] with ω hω
      exact ⟨div_nonneg hω.1 hb.le, (div_le_one hb).2 hω.2⟩
    have hmean : ∀ n : Fin N, ∫ ω, ℓ h (ω n) / b ∂(Measure.pi fun _ : Fin N => P)
        = (∫ x, ℓ h x ∂P) / b := fun n => by
      rw [integral_div]
      congr 1
      exact integral_comp_eval (μ := fun _ : Fin N => P) (i := n)
        (hℓm h).aestronglyMeasurable
    have hH := measure_abs_avg_sub_gt_le hindep hmeas hrange hmean (div_pos htpos hb)
    rw [Fintype.card_fin] at hH
    have hset : {ω : Fin N → Ω | t < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|}
        = {ω | t / b < |(∑ n, ℓ h (ω n) / b) / (N : ℝ) - (∫ x, ℓ h x ∂P) / b|} := by
      ext ω
      have he : (∑ n, ℓ h (ω n) / b) / (N : ℝ) - (∫ x, ℓ h x ∂P) / b
          = ((∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P) / b := by
        rw [← Finset.sum_div, div_right_comm, sub_div]
      simp only [mem_ofPred_eq]
      rw [he, abs_div, abs_of_pos hb, div_lt_div_iff_of_pos_right hb]
    have hexp : -2 * (N : ℝ) * (t / b) ^ 2 = -2 * N * t ^ 2 / b ^ 2 := by
      rw [div_pow]
      ring
    rw [hexp] at hH
    rw [hset]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hH
  /-- Step 2 (union bound). The event is the union over $h\in\mathcal H$ of the events of
  Step 1. -/
  have hU : {ω : Fin N → Ω | ∃ h, t < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|}
      = ⋃ h, {ω | t < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|} := by
    ext ω
    simp
  rw [hU]
  calc (Measure.pi fun _ : Fin N => P).real
        (⋃ h, {ω | t < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|})
      ≤ ∑ h : H, (Measure.pi fun _ : Fin N => P).real
          {ω | t < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _h : H, 2 * Real.exp (-2 * N * t ^ 2 / b ^ 2) :=
        Finset.sum_le_sum fun h _ => hone h
    _ = 2 * Fintype.card H * Real.exp (-2 * N * t ^ 2 / b ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

@[blueprint "thm:flat-geom-neurips"
  (statement := /-- \emph{Learning rate of ERM for a finite class} (explicit version of the
    Setting 1 rate). In the setting of the uniform deviation bound, let $N\ge 1$,
    $\alpha>0$, $R(h):=\mathbb E\,\ell_h(Z)$,
    $\widehat R_N(h):=\frac1N\sum_{n=1}^N\ell_h(Z_n)$ and
    \[
      t_N:=b\sqrt{\frac{\log(2|\mathcal H|/\alpha)}{2N}} .
    \]
    Then with probability at least $1-\alpha$ over the sample, for every $\xi$ and every
    $\xi$-approximate minimizer $\hat h$ of $\widehat R_N$,
    \[
      R(\hat h)\le\min_{h\in\mathcal H}R(h)+2t_N+\xi .
    \]
    The exceptional event is contained in the event of the uniform deviation bound, so
    neither a measurable selection of $\hat h$ nor a concentration of a random denominator is
    needed. For the trace-level log-loss $\ell_\pi(Z)=A_\pi(Z)=\sum_{i\le L}-\log\pi(A_i\mid
    S_i)$ this is the rate $O(\sqrt{\log(|\mathcal H|/\alpha)/N})$. -/)]
theorem erm_excess_risk_le_finite (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ}
    (hN : 0 < N) {b : ℝ} (hb : 0 < b) {ℓ : H → Ω → ℝ} (hℓm : ∀ h, AEMeasurable (ℓ h) P)
    (hℓ : ∀ h, ∀ᵐ x ∂P, ℓ h x ∈ Icc (0 : ℝ) b) {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ (ξ : ℝ) (hhat : H),
          (∀ h, (∑ n, ℓ hhat (ω n)) / (N : ℝ) ≤ (∑ n, ℓ h (ω n)) / (N : ℝ) + ξ) ∧
          ∃ h, ∫ x, ℓ h x ∂P
              + 2 * (b * Real.sqrt (Real.log (2 * Fintype.card H / α) / (2 * N))) + ξ
            < ∫ x, ℓ hhat x ∂P}
      ≤ α := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ,
      t = b * Real.sqrt (Real.log (2 * Fintype.card H / α) / (2 * N)) := ⟨_, rfl⟩
  rw [← ht]
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact mul_nonneg hb.le (Real.sqrt_nonneg _)
  /-- Step 1 (deterministic). If $|\widehat R_N(h)-R(h)|\le t_N$ for all $h$, the ERM
  inequality gives $R(\hat h)\le R(h)+2t_N+\xi$ for every $\xi$-approximate minimizer
  $\hat h$. Hence the exceptional event is contained in
  $\{\exists h:\ |\widehat R_N(h)-R(h)|>t_N\}$. -/
  have hsub : {ω : Fin N → Ω | ∃ (ξ : ℝ) (hhat : H),
        (∀ h, (∑ n, ℓ hhat (ω n)) / (N : ℝ) ≤ (∑ n, ℓ h (ω n)) / (N : ℝ) + ξ) ∧
        ∃ h, ∫ x, ℓ h x ∂P + 2 * t + ξ < ∫ x, ℓ hhat x ∂P}
      ⊆ {ω | ∃ h, t < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|} := by
    rintro ω ⟨ξ, hhat, hmin, h0, hlt⟩
    by_contra hnot
    have hdev : ∀ h, |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P| ≤ t := fun h => by
      by_contra hh
      exact hnot ⟨h, not_le.1 hh⟩
    have hle : ∫ x, ℓ hhat x ∂P ≤ ∫ x, ℓ h0 x ∂P + 2 * t + ξ :=
      erm_risk_le (R := fun h => ∫ x, ℓ h x ∂P)
        (Rhat := fun h => (∑ n, ℓ h (ω n)) / (N : ℝ)) hdev hmin h0
    linarith
  /-- Step 2 (uniform deviation). By the uniform deviation bound the latter event has
  probability at most $2|\mathcal H|e^{-2Nt_N^2/b^2}$. -/
  have hle : (Measure.pi fun _ : Fin N => P).real
      {ω | ∃ (ξ : ℝ) (hhat : H),
        (∀ h, (∑ n, ℓ hhat (ω n)) / (N : ℝ) ≤ (∑ n, ℓ h (ω n)) / (N : ℝ) + ξ) ∧
        ∃ h, ∫ x, ℓ h x ∂P + 2 * t + ξ < ∫ x, ℓ hhat x ∂P}
      ≤ 2 * Fintype.card H * Real.exp (-2 * N * t ^ 2 / b ^ 2) :=
    (measureReal_mono hsub).trans (uniform_deviation_finite P hb hℓm hℓ ht0)
  /-- Step 3 (the choice of $t_N$). If $\alpha\ge 1$ or $\mathcal H=\emptyset$ there is
  nothing to prove. Otherwise $2|\mathcal H|/\alpha>1$, so
  $t_N^2=b^2\log(2|\mathcal H|/\alpha)/(2N)$ and
  $2|\mathcal H|e^{-2Nt_N^2/b^2}=2|\mathcal H|\cdot\alpha/(2|\mathcal H|)=\alpha$. -/
  rcases le_or_gt 1 α with h1 | h1
  · exact measureReal_le_one.trans h1
  rcases isEmpty_or_nonempty H with hH | hH
  · calc (Measure.pi fun _ : Fin N => P).real
          {ω | ∃ (ξ : ℝ) (hhat : H),
            (∀ h, (∑ n, ℓ hhat (ω n)) / (N : ℝ) ≤ (∑ n, ℓ h (ω n)) / (N : ℝ) + ξ) ∧
            ∃ h, ∫ x, ℓ h x ∂P + 2 * t + ξ < ∫ x, ℓ hhat x ∂P}
        ≤ 2 * Fintype.card H * Real.exp (-2 * N * t ^ 2 / b ^ 2) := hle
      _ = 0 := by
          rw [Fintype.card_eq_zero]
          simp
      _ ≤ α := hα.le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hcard : (1 : ℝ) ≤ Fintype.card H := by
    exact_mod_cast Fintype.card_pos (α := H)
  have hc0 : (Fintype.card H : ℝ) ≠ 0 := by linarith
  have hx : 1 ≤ 2 * (Fintype.card H : ℝ) / α := by
    rw [le_div_iff₀ hα]
    linarith
  have hxpos : 0 < 2 * (Fintype.card H : ℝ) / α := lt_of_lt_of_le one_pos hx
  have hlog : 0 ≤ Real.log (2 * Fintype.card H / α) := Real.log_nonneg hx
  have hsq : t ^ 2 = b ^ 2 * (Real.log (2 * Fintype.card H / α) / (2 * N)) := by
    rw [ht, mul_pow, Real.sq_sqrt (div_nonneg hlog (by positivity))]
  have hneg : -2 * (N : ℝ) * t ^ 2 / b ^ 2 = -Real.log (2 * Fintype.card H / α) := by
    rw [hsq]
    field_simp
  calc (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ (ξ : ℝ) (hhat : H),
          (∀ h, (∑ n, ℓ hhat (ω n)) / (N : ℝ) ≤ (∑ n, ℓ h (ω n)) / (N : ℝ) + ξ) ∧
          ∃ h, ∫ x, ℓ h x ∂P + 2 * t + ξ < ∫ x, ℓ hhat x ∂P}
      ≤ 2 * Fintype.card H * Real.exp (-2 * N * t ^ 2 / b ^ 2) := hle
    _ = α := by
        rw [hneg, Real.exp_neg, Real.exp_log hxpos, inv_div]
        field_simp

@[blueprint "cor:erm-random-denom"
  (statement := /-- \emph{ERM for the occurrence-weighted empirical risk} (replaces the
    random-denominator uniform convergence bound). In the setting of the learning rate of
    ERM, let $L:\Omega\to\mathbb R$ be an arbitrary function (the trace length) and
    $\bar L_N:=\frac1N\sum_n L(Z_n)$. With probability at least $1-\alpha$, for every $\xi$
    and every $\xi$-approximate minimizer $\hat h$ of the ratio
    \[
      \widehat R_N^{\mathrm{occ}}(h):=\frac{\sum_{n=1}^N\ell_h(Z_n)}{\sum_{n=1}^N L(Z_n)}
    \]
    on a sample with $\sum_n L(Z_n)>0$,
    \[
      \mathbb E\,\ell_{\hat h}(Z)\le\min_{h\in\mathcal H}\mathbb E\,\ell_h(Z)
        +2t_N+\xi\,\bar L_N .
    \]
    The denominator does not depend on $h$, so $\hat h$ is a $(\xi\bar L_N)$-approximate
    minimizer of $\frac1N\sum_n\ell_h(Z_n)$; no assumption on $L$ is needed. -/)]
theorem erm_excess_risk_le_finite_ratio (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ}
    (hN : 0 < N) {b : ℝ} (hb : 0 < b) {ℓ : H → Ω → ℝ} (hℓm : ∀ h, AEMeasurable (ℓ h) P)
    (hℓ : ∀ h, ∀ᵐ x ∂P, ℓ h x ∈ Icc (0 : ℝ) b) {α : ℝ} (hα : 0 < α) (len : Ω → ℝ) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ (ξ : ℝ) (hhat : H), 0 < ∑ n, len (ω n) ∧
          (∀ h, (∑ n, ℓ hhat (ω n)) / (∑ n, len (ω n))
            ≤ (∑ n, ℓ h (ω n)) / (∑ n, len (ω n)) + ξ) ∧
          ∃ h, ∫ x, ℓ h x ∂P
              + 2 * (b * Real.sqrt (Real.log (2 * Fintype.card H / α) / (2 * N)))
              + ξ * ((∑ n, len (ω n)) / (N : ℝ))
            < ∫ x, ℓ hhat x ∂P}
      ≤ α := by
  /-- The event is contained in the exceptional event of the learning rate of ERM with
  tolerance $\xi\bar L_N$: by the ratio lemma, a $\xi$-approximate minimizer of
  $\sum_n\ell_h(Z_n)/\sum_n L(Z_n)$ is a $(\xi\sum_nL(Z_n))$-approximate minimizer of
  $\sum_n\ell_h(Z_n)$, i.e.\ a $(\xi\bar L_N)$-approximate minimizer of the average. -/
  refine (measureReal_mono ?_).trans (erm_excess_risk_le_finite P hN hb hℓm hℓ hα)
  rintro ω ⟨ξ, hhat, hpos, hmin, h0, hlt⟩
  refine ⟨ξ * ((∑ n, len (ω n)) / (N : ℝ)), hhat, fun h => ?_, h0, hlt⟩
  have h1 : ∑ n, ℓ hhat (ω n) ≤ ∑ n, ℓ h (ω n) + ξ * ∑ n, len (ω n) :=
    (approxMin_div_iff (F := fun h => ∑ n, ℓ h (ω n)) hpos).1 hmin h
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have key : ((∑ n, ℓ h (ω n)) / (N : ℝ) + ξ * ((∑ n, len (ω n)) / (N : ℝ))) * N
      = ∑ n, ℓ h (ω n) + ξ * ∑ n, len (ω n) := by
    field_simp
  rw [div_le_iff₀ hNpos, key]
  exact h1

end Finite

/-! ## From the log-loss to the imitation error -/

section LogLoss

variable {S A : Type*} [MeasurableSpace S] [Fintype A] {μ : Measure S} {q π π' : S → A → ℝ}

@[blueprint "lem:logloss-decomp"
  (statement := /-- \emph{Decomposition of the log-loss.} For a decision model
    $(\mu,q,\pi)$ such that $s\mapsto H(q(\cdot\mid s))$ is integrable,
    \[
      R(\pi)=\bar H+e(\pi),
    \]
    where $R(\pi)=\mathbb E[\mathrm{CE}(q(\cdot\mid S),\pi(\cdot\mid S))]$ is the log-loss
    risk, $\bar H=\mathbb E[H(q(\cdot\mid S))]$ the conditional entropy of the teacher and
    $e(\pi)=\mathbb E[\mathrm{KL}(q(\cdot\mid S)\|\pi(\cdot\mid S))]$ the imitation error. -/)]
theorem logLossRisk_eq_teacherEntropy_add_imitationError (hM : IsDecisionModel μ q π)
    (hent : Integrable (fun s => entFin (q s)) μ) :
    logLossRisk μ q π = teacherEntropy μ q + imitationError μ q π := by
  /-- Step 1 (pointwise). For every state,
  $\mathrm{CE}(q,\pi)=H(q)+\mathrm{KL}(q\|\pi)$: for an action with $q(a)>0$ also
  $\pi(a)>0$ and $\log(q(a)/\pi(a))=\log q(a)-\log\pi(a)$; the other actions contribute
  $0$ to the three sums. -/
  have hpt : ∀ s, ceFin (q s) (π s) = entFin (q s) + klFin (q s) (π s) := by
    intro s
    have h : ∑ a, q s a * Real.log (q s a / π s a)
        = ∑ a, q s a * Real.log (q s a) - ∑ a, q s a * Real.log (π s a) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hqa : q s a = 0
      · simp [hqa]
      · have hπa : π s a ≠ 0 := fun h0 => hqa (hM.ac s a h0)
        rw [Real.log_div hqa hπa]
        ring
    unfold ceFin entFin klFin
    linarith
  /-- Step 2: integrate over $s\sim\mu$; both terms on the right are integrable. -/
  unfold logLossRisk teacherEntropy imitationError
  rw [← integral_add hent hM.kl_int]
  exact integral_congr_ae (ae_of_all _ hpt)

@[blueprint "cor:excess-logloss"
  (statement := /-- \emph{The excess log-loss is the excess imitation error.} For two
    students $\pi,\pi'$ of the same teacher (two decision models $(\mu,q,\pi)$,
    $(\mu,q,\pi')$ with integrable teacher entropy),
    \[
      R(\pi)-R(\pi')=e(\pi)-e(\pi') ,
    \]
    because the entropy term does not depend on the student. -/)]
theorem logLossRisk_sub_logLossRisk (hM : IsDecisionModel μ q π)
    (hM' : IsDecisionModel μ q π') (hent : Integrable (fun s => entFin (q s)) μ) :
    logLossRisk μ q π - logLossRisk μ q π' = imitationError μ q π - imitationError μ q π' := by
  rw [logLossRisk_eq_teacherEntropy_add_imitationError hM hent,
    logLossRisk_eq_teacherEntropy_add_imitationError hM' hent]
  ring

end LogLoss

section Imitation

variable {Ω : Type*} [MeasurableSpace Ω] {H : Type*} [Fintype H] {S A : Type*}
  [MeasurableSpace S] [Fintype A]

@[blueprint "cor:erm-imitation"
  (statement := /-- \emph{Learning rate of the imitation error} (Setting 1, and Setting 2 with
    a posterior mismatch). Let $\{\pi_h\}_{h\in\mathcal H}$ be a finite policy class such
    that every $(\mu,q,\pi_h)$ is a decision model, with integrable teacher entropy. Let
    $\ell_h:\Omega\to[0,b]$ be the trace-level losses, and assume that their expectations
    are the log-loss risks up to an error $\delta$: for some $\bar L>0$ (the average number
    of decisions),
    \[
      \bigl|\mathbb E\,\ell_h(Z)-\bar L\,R(\pi_h)\bigr|\le\delta\qquad(h\in\mathcal H).
    \]
    ($\delta=0$ when the training traces follow the true occurrence law;
    $\delta=\bar L\,B\sqrt{\Delta_{\mathrm{post}}/2}$ for posterior-weighted objectives, by the
    posterior-mismatch lemma.) Then with probability at least $1-\alpha$, for every $\xi$ and
    every $\xi$-approximate minimizer $\hat h$ of the occurrence-weighted empirical risk
    $\sum_n\ell_h(Z_n)/\sum_n L(Z_n)$ on a sample with $\sum_nL(Z_n)>0$,
    \[
      e(\pi_{\hat h})\le\min_{h\in\mathcal H}e(\pi_h)
        +\frac{2t_N+\xi\,\bar L_N+2\delta}{\bar L},
      \qquad t_N=b\sqrt{\frac{\log(2|\mathcal H|/\alpha)}{2N}},\quad
      \bar L_N=\frac1N\sum_{n=1}^N L(Z_n).
    \] -/)]
theorem erm_imitationError_le_finite (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ}
    (hN : 0 < N) {b : ℝ} (hb : 0 < b) {ℓ : H → Ω → ℝ} (hℓm : ∀ h, AEMeasurable (ℓ h) P)
    (hℓ : ∀ h, ∀ᵐ x ∂P, ℓ h x ∈ Icc (0 : ℝ) b) {α : ℝ} (hα : 0 < α) (len : Ω → ℝ)
    {μ : Measure S} {q : S → A → ℝ} {π : H → S → A → ℝ}
    (hM : ∀ h, IsDecisionModel μ q (π h)) (hent : Integrable (fun s => entFin (q s)) μ)
    {Lbar δ : ℝ} (hL : 0 < Lbar)
    (hrisk : ∀ h, |∫ x, ℓ h x ∂P - Lbar * logLossRisk μ q (π h)| ≤ δ) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ (ξ : ℝ) (hhat : H), 0 < ∑ n, len (ω n) ∧
          (∀ h, (∑ n, ℓ hhat (ω n)) / (∑ n, len (ω n))
            ≤ (∑ n, ℓ h (ω n)) / (∑ n, len (ω n)) + ξ) ∧
          ∃ h, imitationError μ q (π h)
              + (2 * (b * Real.sqrt (Real.log (2 * Fintype.card H / α) / (2 * N)))
                + ξ * ((∑ n, len (ω n)) / (N : ℝ)) + 2 * δ) / Lbar
            < imitationError μ q (π hhat)}
      ≤ α := by
  /-- The event is contained in the exceptional event of the occurrence-weighted ERM bound.
  Indeed, if $\mathbb E\,\ell_{\hat h}\le\mathbb E\,\ell_h+2t_N+\xi\bar L_N$ then, by the
  assumption on the expectations,
  $\bar L\,(R(\pi_{\hat h})-R(\pi_h))\le 2t_N+\xi\bar L_N+2\delta$, and
  $R(\pi_{\hat h})-R(\pi_h)=e(\pi_{\hat h})-e(\pi_h)$ since the entropy term cancels. -/
  refine (measureReal_mono ?_).trans
    (erm_excess_risk_le_finite_ratio P hN hb hℓm hℓ hα len)
  rintro ω ⟨ξ, hhat, hpos, hmin, h0, hlt⟩
  refine ⟨ξ, hhat, hpos, hmin, h0, ?_⟩
  have hsub := logLossRisk_sub_logLossRisk (hM hhat) (hM h0) hent
  have h1 := abs_le.1 (hrisk hhat)
  have h2 := abs_le.1 (hrisk h0)
  have hlt' : (2 * (b * Real.sqrt (Real.log (2 * Fintype.card H / α) / (2 * N)))
        + ξ * ((∑ n, len (ω n)) / (N : ℝ)) + 2 * δ) / Lbar
      < imitationError μ q (π hhat) - imitationError μ q (π h0) := by
    linarith
  have hexp : (logLossRisk μ q (π hhat) - logLossRisk μ q (π h0)) * Lbar
      = Lbar * logLossRisk μ q (π hhat) - Lbar * logLossRisk μ q (π h0) := by
    ring
  rw [div_lt_iff₀ hL, ← hsub, hexp] at hlt'
  linarith [h1.1, h2.2]

end Imitation

/-! ## Posterior mismatch -/

section Mismatch

variable {M : Type*} [Fintype M]

@[blueprint "lem:posterior-mismatch-neurips"
  (statement := /-- \emph{Posterior mismatch} (finite latent space). Let $\nu,p$ be
    probability vectors on a finite set $\mathcal M$ such that $p(m)=0$ implies $\nu(m)=0$,
    and let $f:\mathcal M\to[0,B]$. Then
    \[
      \Bigl|\sum_m\nu(m)f(m)-\sum_m p(m)f(m)\Bigr|
        \le B\sqrt{\mathrm{KL}(\nu\|p)/2} .
    \]
    With $\nu$ the decision-pair law induced by the inferred posterior, $p$ the one induced
    by the true posterior and $f=\ell_\pi$ the log-loss of a policy with probability floor
    $\rho$, $B=\log(1/\rho)$, this is
    $|R^\star(\pi)-R^\phi(\pi)|\le B\sqrt{\Delta^{\mathrm{occ}}_{\mathrm{post}}(\phi)/2}$,
    uniformly over the policy class. -/)]
theorem posterior_mismatch_fin {ν p : M → ℝ} (hν : IsPMF ν) (hp : IsPMF p)
    (hac : ∀ m, p m = 0 → ν m = 0) {f : M → ℝ} {B : ℝ} (hf0 : ∀ m, 0 ≤ f m)
    (hfB : ∀ m, f m ≤ B) :
    |∑ m, ν m * f m - ∑ m, p m * f m| ≤ B * Real.sqrt (klFin ν p / 2) := by
  have hB : 0 ≤ B := by
    have hne : Nonempty M := by
      by_contra hem
      rw [not_nonempty_iff] at hem
      have h1 := hν.sum_eq_one
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨m⟩ := hne
    exact (hf0 m).trans (hfB m)
  /-- Step 1 (centering). Since $\sum_m(\nu(m)-p(m))=0$,
  $\sum_m\nu(m)f(m)-\sum_mp(m)f(m)=\sum_m(\nu(m)-p(m))(f(m)-B/2)$. -/
  have h1 : ∑ m, ν m * f m - ∑ m, p m * f m = ∑ m, (ν m - p m) * (f m - B / 2) := by
    have h0 : ∑ m, (ν m - p m) = 0 := by
      rw [Finset.sum_sub_distrib, hν.sum_eq_one, hp.sum_eq_one, sub_self]
    have h' : ∑ m, (ν m - p m) * (f m - B / 2)
        = ∑ m, (ν m * f m - p m * f m) - B / 2 * ∑ m, (ν m - p m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [h', h0, mul_zero, sub_zero, Finset.sum_sub_distrib]
  /-- Step 2 (bounded loss). As $|f(m)-B/2|\le B/2$, the absolute value is at most
  $\frac B2\sum_m|\nu(m)-p(m)|=B\,\mathrm{TV}(\nu,p)$. -/
  have h2 : |∑ m, (ν m - p m) * (f m - B / 2)| ≤ B / 2 * ∑ m, |ν m - p m| := by
    calc |∑ m, (ν m - p m) * (f m - B / 2)|
        ≤ ∑ m, |(ν m - p m) * (f m - B / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m, B / 2 * |ν m - p m| := Finset.sum_le_sum fun m _ => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (abs_le.2 ⟨by linarith [hf0 m], by linarith [hfB m]⟩) (abs_nonneg _)
      _ = B / 2 * ∑ m, |ν m - p m| := by rw [Finset.mul_sum]
  /-- Step 3 (Pinsker). $\sum_m|\nu(m)-p(m)|\le\sqrt{2\,\mathrm{KL}(\nu\|p)}$, and
  $\frac B2\sqrt{2\,\mathrm{KL}}=B\sqrt{\mathrm{KL}/2}$. -/
  have hpin : (∑ m, |ν m - p m|) ^ 2 ≤ 2 * klFin ν p :=
    pinsker_fin hν.nonneg hp.nonneg hν.sum_eq_one hp.sum_eq_one hac
  have h3 : ∑ m, |ν m - p m| ≤ Real.sqrt (2 * klFin ν p) := by
    have h := Real.abs_le_sqrt hpin
    rwa [abs_of_nonneg (Finset.sum_nonneg fun m _ => abs_nonneg _)] at h
  have h4 : B / 2 * Real.sqrt (2 * klFin ν p) = B * Real.sqrt (klFin ν p / 2) := by
    have h : 2 * klFin ν p = 2 ^ 2 * (klFin ν p / 2) := by ring
    rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  rw [h1]
  calc |∑ m, (ν m - p m) * (f m - B / 2)|
      ≤ B / 2 * ∑ m, |ν m - p m| := h2
    _ ≤ B / 2 * Real.sqrt (2 * klFin ν p) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = B * Real.sqrt (klFin ν p / 2) := h4

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}

@[blueprint "lem:graph-posterior-mismatch"
  (statement := /-- \emph{Graph posterior mismatch.} Let $(\mathcal Z,\rho)$ be the
    probability space of observed traces $z=(s_0,y)$, let $p(\cdot\mid z)$ be the true
    posterior and $\nu(\cdot\mid z)$ the inferred posterior over a finite set $\mathcal M$
    of proof graphs, both depending measurably on $z$, with $\nu(\cdot\mid z)\ll p(\cdot\mid
    z)$, and let $f:\mathcal Z\times\mathcal M\to[0,B]$ be measurable in $z$ (the graph
    log-loss of a predictor). Assume that
    $z\mapsto\mathrm{KL}(\nu(\cdot\mid z)\|p(\cdot\mid z))$ is integrable and set
    $\Delta_{\mathrm{post}}:=\mathbb E_{Z\sim\rho}\,
      \mathrm{KL}(\nu(\cdot\mid Z)\|p(\cdot\mid Z))$. Then
    \[
      \Bigl|\mathbb E_{Z}\sum_m\nu(m\mid Z)f(Z,m)-\mathbb E_{Z}\sum_m p(m\mid Z)f(Z,m)\Bigr|
        \le B\sqrt{\Delta_{\mathrm{post}}/2},
    \]
    i.e.\ $|R^{\phi}_{\mathcal M}(g)-R_{\mathcal M}(g)|\le B\sqrt{\Delta_{\mathrm{post}}/2}$
    for the soft-label risk and the true graph risk. -/)]
theorem graph_posterior_mismatch [IsProbabilityMeasure ρ] {ν p : Z → M → ℝ}
    (hν : ∀ z, IsPMF (ν z)) (hp : ∀ z, IsPMF (p z)) (hac : ∀ z m, p z m = 0 → ν z m = 0)
    (hνm : ∀ m, Measurable fun z => ν z m) (hpm : ∀ m, Measurable fun z => p z m)
    {f : Z → M → ℝ} {B : ℝ} (hf0 : ∀ z m, 0 ≤ f z m) (hfB : ∀ z m, f z m ≤ B)
    (hfm : ∀ m, Measurable fun z => f z m)
    (hkl : Integrable (fun z => klFin (ν z) (p z)) ρ) :
    |∫ z, ∑ m, ν z m * f z m ∂ρ - ∫ z, ∑ m, p z m * f z m ∂ρ|
      ≤ B * Real.sqrt ((∫ z, klFin (ν z) (p z) ∂ρ) / 2) := by
  /-- Step 0 (integrability). For a measurable family $r(\cdot\mid z)$ of probability
  vectors, $z\mapsto\sum_m r(m\mid z)f(z,m)$ is measurable with values in $[0,B]$, hence
  integrable. -/
  have hbdd : ∀ r : Z → M → ℝ, (∀ z, IsPMF (r z)) →
      ∀ z, ∑ m, r z m * f z m ∈ Icc (0 : ℝ) B := by
    intro r hr z
    constructor
    · exact Finset.sum_nonneg fun m _ => mul_nonneg ((hr z).nonneg m) (hf0 z m)
    · calc ∑ m, r z m * f z m ≤ ∑ m, r z m * B :=
            Finset.sum_le_sum fun m _ =>
              mul_le_mul_of_nonneg_left (hfB z m) ((hr z).nonneg m)
        _ = B := by rw [← Finset.sum_mul, (hr z).sum_eq_one, one_mul]
  have hint : ∀ r : Z → M → ℝ, (∀ z, IsPMF (r z)) → (∀ m, Measurable fun z => r z m) →
      Integrable (fun z => ∑ m, r z m * f z m) ρ := by
    intro r hr hrm
    refine Integrable.of_mem_Icc 0 B ?_ (ae_of_all _ (hbdd r hr))
    exact (Finset.measurable_sum _ fun m _ => (hrm m).mul (hfm m)).aemeasurable
  have hB : 0 ≤ B := by
    obtain ⟨z⟩ := ρ.nonempty_of_neZero
    exact (hbdd ν hν z).1.trans (hbdd ν hν z).2
  /-- Step 1 (pointwise). For every $z$, the posterior-mismatch lemma on $\mathcal M$ gives
  $|\sum_m\nu(m\mid z)f(z,m)-\sum_mp(m\mid z)f(z,m)|
  \le B\sqrt{\mathrm{KL}(\nu(\cdot\mid z)\|p(\cdot\mid z))/2}$. -/
  have hpt : ∀ z, |∑ m, ν z m * f z m - ∑ m, p z m * f z m|
      ≤ B * Real.sqrt (klFin (ν z) (p z) / 2) := fun z =>
    posterior_mismatch_fin (hν z) (hp z) (hac z) (hf0 z) (hfB z)
  /-- Step 2 (Jensen). The divergence is nonnegative (Pinsker), $\sqrt{\cdot}$ is concave
  on $[0,\infty)$ and $\sqrt x\le x+1$, so
  $\mathbb E\sqrt{\mathrm{KL}(Z)/2}\le\sqrt{\mathbb E\,\mathrm{KL}(Z)/2}$. -/
  have hkl0 : ∀ z, 0 ≤ klFin (ν z) (p z) / 2 := fun z => by
    have h : (∑ m, |ν z m - p z m|) ^ 2 ≤ 2 * klFin (ν z) (p z) :=
      pinsker_fin (hν z).nonneg (hp z).nonneg (hν z).sum_eq_one (hp z).sum_eq_one (hac z)
    have h2 : 0 ≤ 2 * klFin (ν z) (p z) := (sq_nonneg _).trans h
    linarith
  have hkl2 : Integrable (fun z => klFin (ν z) (p z) / 2) ρ := hkl.div_const 2
  have hbd : Integrable (fun z => klFin (ν z) (p z) / 2 + 1) ρ :=
    hkl2.add (integrable_const 1)
  have hsqrt : Integrable (fun z => Real.sqrt (klFin (ν z) (p z) / 2)) ρ := by
    refine Integrable.mono' hbd
      (Real.continuous_sqrt.comp_aestronglyMeasurable hkl2.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    have hx := hkl0 z
    change ‖Real.sqrt (klFin (ν z) (p z) / 2)‖ ≤ klFin (ν z) (p z) / 2 + 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have hjensen : ∫ z, Real.sqrt (klFin (ν z) (p z) / 2) ∂ρ
      ≤ Real.sqrt (∫ z, klFin (ν z) (p z) / 2 ∂ρ) :=
    Real.strictConcaveOn_sqrt.concaveOn.le_map_integral Real.continuous_sqrt.continuousOn
      isClosed_Ici (ae_of_all _ fun z => mem_Ici.2 (hkl0 z)) hkl2 hsqrt
  /-- Step 3: integrate the pointwise bound over $z\sim\rho$ and apply Step 2. -/
  calc |∫ z, ∑ m, ν z m * f z m ∂ρ - ∫ z, ∑ m, p z m * f z m ∂ρ|
      = |∫ z, (∑ m, ν z m * f z m - ∑ m, p z m * f z m) ∂ρ| := by
        rw [integral_sub (hint ν hν hνm) (hint p hp hpm)]
    _ ≤ ∫ z, |∑ m, ν z m * f z m - ∑ m, p z m * f z m| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ z, B * Real.sqrt (klFin (ν z) (p z) / 2) ∂ρ :=
        integral_mono ((hint ν hν hνm).sub (hint p hp hpm)).abs (hsqrt.const_mul B) hpt
    _ = B * ∫ z, Real.sqrt (klFin (ν z) (p z) / 2) ∂ρ := integral_const_mul _ _
    _ ≤ B * Real.sqrt (∫ z, klFin (ν z) (p z) / 2 ∂ρ) :=
        mul_le_mul_of_nonneg_left hjensen hB
    _ = B * Real.sqrt ((∫ z, klFin (ν z) (p z) ∂ρ) / 2) := by rw [integral_div]

@[blueprint "cor:observed-graph-main"
  (statement := /-- \emph{Observed graph labels.} If the inferred posterior equals the true
    posterior, $\nu(\cdot\mid z)=p(\cdot\mid z)$ for all $z$ (in particular when the graph
    label is observed and both are the point mass at it), then
    $\mathrm{KL}(\nu(\cdot\mid z)\|p(\cdot\mid z))=0$, so the mismatch term vanishes,
    $\Delta_{\mathrm{post}}=0$, the bound of the graph posterior-mismatch lemma reads $0$, and
    the soft-label risk is the true risk: the graph predictor and the policies are trained
    by ordinary supervised ERM. -/)]
theorem graph_posterior_mismatch_observed {ν p : Z → M → ℝ} (heq : ∀ z, ν z = p z)
    (f : Z → M → ℝ) (B : ℝ) :
    ∫ z, klFin (ν z) (p z) ∂ρ = 0 ∧
      B * Real.sqrt ((∫ z, klFin (ν z) (p z) ∂ρ) / 2) = 0 ∧
      ∫ z, ∑ m, ν z m * f z m ∂ρ = ∫ z, ∑ m, p z m * f z m ∂ρ := by
  /-- $\mathrm{KL}(p\|p)=\sum_mp(m)\log(p(m)/p(m))=0$ termwise, so the integrand of
  $\Delta_{\mathrm{post}}$ vanishes identically. -/
  have hself : ∀ z, klFin (ν z) (p z) = 0 := by
    intro z
    rw [heq z]
    unfold klFin
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h : p z m = 0
    · simp [h]
    · rw [div_self h, Real.log_one, mul_zero]
  have h0 : ∫ z, klFin (ν z) (p z) ∂ρ = 0 := by
    simp only [hself, integral_zero]
  refine ⟨h0, ?_, ?_⟩
  · rw [h0, zero_div, Real.sqrt_zero, mul_zero]
  · simp only [heq]

end Mismatch

end LeanStatProve.Hier
