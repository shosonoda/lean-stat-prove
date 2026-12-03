import LeanStatProve.Setting.Learning
import LeanStatProve.ToMathlib.Separated
import LeanStatProve.ToMathlib.IIDCover

/-!
# Sample coverage from the exploration distribution (`lem:app-coverage`)

* `pi_not_net_le`: the general statement. If `q (B(z, ρ)) ≥ p₁ > 0` and
  `q (B(z, 2ρ)) ≥ p₂` for every `z ∈ C`, then `N` i.i.d. samples from `q` fail to be a
  `4ρ`-net of `C` with probability at most `exp (-N p₂) / p₁`.
* `covRadius_pos`, `covRadius_div_four_rpow`, `half_lt_log_div`: the arithmetic of the
  covering radius.
* `coverage`: the paper's lemma, with the explicit constant `C_cov = 4`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LeanStatProve

variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

@[blueprint "lem:pi-not-net-le"
  (statement := /-- \emph{Coverage by i.i.d.\ samples, general form.} Let $q$ be a
    probability measure on a pseudo-metric space, $\mathcal C$ a set, $\rho>0$, $p_1>0$ and
    $p_2\in\mathbb R$ such that $q(B(z,\rho))\ge p_1$ and $q(B(z,2\rho))\ge p_2$ for every
    $z\in\mathcal C$. Then the probability that $N$ i.i.d.\ samples from $q$ do not form a
    $4\rho$-net of $\mathcal C$ is at most $e^{-Np_2}/p_1$. -/)]
theorem pi_not_net_le (q : Measure Z) [IsProbabilityMeasure q] (C : Set Z) {ρ p₁ p₂ : ℝ}
    {N : ℕ} (hρ : 0 < ρ) (hp₁ : 0 < p₁)
    (h₁ : ∀ z ∈ C, ENNReal.ofReal p₁ ≤ q (Metric.ball z ρ))
    (h₂ : ∀ z ∈ C, ENNReal.ofReal p₂ ≤ q (Metric.ball z (2 * ρ))) :
    (Measure.pi fun _ : Fin N => q) {ω | ¬ ∀ z ∈ C, ∃ i, dist z (ω i) < 4 * ρ}
      ≤ ENNReal.ofReal (Real.exp (-(N * p₂)) / p₁) := by
  /-- Step 1: a maximal $2\rho$-separated subset $T$ of $\mathcal C$ is a finite
  $2\rho$-net of $\mathcal C$, and $|T|\le 1/p_1$ because the balls $B(x,\rho)$, $x\in T$,
  are disjoint. -/
  obtain ⟨T, hTC, hTcard, hTnet⟩ := exists_finset_net_of_measure_ball_ge q C hρ hp₁ h₁
  have hcard : (T.card : ℝ≥0∞) ≤ ENNReal.ofReal (1 / p₁) :=
    calc (T.card : ℝ≥0∞) = ENNReal.ofReal (T.card : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (1 / p₁) := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp₁).2 hTcard)
  /-- Step 2: if every ball $B(x,2\rho)$, $x\in T$, contains a sample point, then the sample
  is a $4\rho$-net of $\mathcal C$ (triangle inequality). -/
  have hsub : {ω : Fin N → Z | ¬ ∀ z ∈ C, ∃ i, dist z (ω i) < 4 * ρ} ⊆
      {ω | ¬ ∀ x ∈ T, ∃ i, dist x (ω i) < 2 * ρ} := by
    refine fun ω hω => (?_ : ¬ ∀ x ∈ T, ∃ i, dist x (ω i) < 2 * ρ)
    intro hall
    refine (show ¬ ∀ z ∈ C, ∃ i, dist z (ω i) < 4 * ρ from hω) fun z hz => ?_
    obtain ⟨x, hx, hzx⟩ := hTnet z hz
    obtain ⟨i, hi⟩ := hall x hx
    exact ⟨i, by linarith [dist_triangle z x (ω i)]⟩
  /-- Step 3: the probability that some ball $B(x,2\rho)$, $x\in T$, is missed is at most
  $|T|\,e^{-Np_2}\le e^{-Np_2}/p_1$. -/
  calc (Measure.pi fun _ : Fin N => q) {ω | ¬ ∀ z ∈ C, ∃ i, dist z (ω i) < 4 * ρ}
      ≤ (Measure.pi fun _ : Fin N => q) {ω | ¬ ∀ x ∈ T, ∃ i, dist x (ω i) < 2 * ρ} :=
        measure_mono hsub
    _ ≤ T.card * ENNReal.ofReal (Real.exp (-(Fintype.card (Fin N) * p₂))) :=
        pi_not_forall_exists_dist_lt_le q T fun x hx => h₂ x (hTC (Finset.mem_coe.2 hx))
    _ ≤ ENNReal.ofReal (1 / p₁) * ENNReal.ofReal (Real.exp (-(N * p₂))) := by
        rw [Fintype.card_fin]
        gcongr
    _ = ENNReal.ofReal (Real.exp (-(N * p₂)) / p₁) := by
        rw [← ENNReal.ofReal_mul (one_div_pos.2 hp₁).le]
        congr 1
        ring

@[blueprint "lem:cov-radius-pos"
  (statement := /-- If $c>0$ and $\log(4N/\delta)/N>0$ then the covering radius
    $\eta=4c^{-1/d}(\log(4N/\delta)/N)^{1/d}$ is positive. -/)]
theorem covRadius_pos {c d δ : ℝ} {N : ℕ} (hc : 0 < c)
    (hL : 0 < Real.log (4 * N / δ) / N) : 0 < covRadius c d N δ := by
  unfold covRadius
  exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hc _))
    (Real.rpow_pos_of_pos hL _)

@[blueprint "lem:cov-radius-div-four-rpow"
  (statement := /-- If $c,d>0$ and $\log(4N/\delta)/N\ge 0$ then the covering radius
    $\eta=4c^{-1/d}(\log(4N/\delta)/N)^{1/d}$ satisfies
    $(\eta/4)^{d}=c^{-1}\log(4N/\delta)/N$. -/)]
theorem covRadius_div_four_rpow {c d δ : ℝ} {N : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hL : 0 ≤ Real.log (4 * N / δ) / N) :
    (covRadius c d N δ / 4) ^ d = c⁻¹ * (Real.log (4 * N / δ) / N) := by
  have h4 : covRadius c d N δ / 4
      = c ^ (-1 / d) * (Real.log (4 * N / δ) / N) ^ (1 / d) := by
    unfold covRadius
    ring
  rw [h4, Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hL _),
    ← Real.rpow_mul hc.le, ← Real.rpow_mul hL, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne', Real.rpow_neg_one, Real.rpow_one]

@[blueprint "lem:half-lt-log-div"
  (statement := /-- If $N\ge 1$ and $0<\delta<1$ then
    $\log(4N/(2\delta))=\log(2N/\delta)>\log 2>1/2$. -/)]
theorem half_lt_log_div {δ : ℝ} {N : ℕ} (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 / 2 < Real.log (4 * N / (2 * δ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (2 : ℝ) < 4 * N / (2 * δ) := by
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * δ)]
    linarith
  have h3 : Real.log 2 < Real.log (4 * N / (2 * δ)) := Real.log_lt_log (by norm_num) h2
  have h4 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h5 : (1 / 2 : ℝ) < 0.6931471803 := by norm_num
  linarith

@[blueprint "lem:app-coverage"
  (statement := /-- \emph{Sample coverage from the exploration distribution.} Let $q$ be a
    probability measure with $q(B(z,r))\ge c\,r^{d}$ for all $z\in\mathcal C$ and
    $0<r\le r_0$, where $c,d>0$. Let $N\ge 1$, $\delta\in(0,1)$ and
    \[
      \eta:=C_{\mathrm{cov}}\,c^{-1/d}\Bigl(\frac{\log(2N/\delta)}{N}\Bigr)^{1/d},
      \qquad C_{\mathrm{cov}}=4,
    \]
    and assume $\eta\le 2r_0$. Then with probability at least $1-\delta$, the $N$ i.i.d.\
    samples from $q$ form an $\eta$-net of $\mathcal C$. Compactness of $\mathcal C$ is not
    needed. -/)]
theorem coverage (q : Measure Z) [IsProbabilityMeasure q] (C : Set Z) {c d r₀ δ : ℝ} {N : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hmass : LocalMass q C c d r₀) (hη : covRadius c d N (2 * δ) ≤ 2 * r₀) :
    (Measure.pi fun _ : Fin N => q)
        {ω | ¬ ∀ z ∈ C, ∃ i, dist z (ω i) < covRadius c d N (2 * δ)}
      ≤ ENNReal.ofReal δ := by
  /-- Step 1 (constants): put $L:=\log(4N/(2\delta))=\log(2N/\delta)$. Since $N\ge 1$ and
  $\delta<1$, $L>\log 2>1/2$. Hence $\eta>0$ and $(\eta/4)^d=c^{-1}L/N$,
  $(\eta/2)^d=2^d c^{-1}L/N$. -/
  set η := covRadius c d N (2 * δ) with hηdef
  set L := Real.log (4 * N / (2 * δ)) with hLdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hL : 1 / 2 < L := half_lt_log_div hN hδ hδ1
  have hLpos : 0 < L := by linarith
  have hLN : 0 < L / N := div_pos hLpos hNpos
  have hηpos : 0 < η := covRadius_pos (δ := 2 * δ) hc hLN
  have hη4pos : 0 < η / 4 := by linarith
  have hη4 : (η / 4) ^ d = c⁻¹ * (L / N) := covRadius_div_four_rpow (δ := 2 * δ) hc hd hLN.le
  have h2d : (1 : ℝ) ≤ 2 ^ d := Real.one_le_rpow (by norm_num) hd.le
  have hp₁ : c * (η / 4) ^ d = L / N := by
    rw [hη4, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hp₂ : c * (2 * (η / 4)) ^ d = 2 ^ d * (L / N) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hη4pos.le, hη4]
    calc c * (2 ^ d * (c⁻¹ * (L / N))) = 2 ^ d * (c * c⁻¹) * (L / N) := by ring
      _ = 2 ^ d * (L / N) := by rw [mul_inv_cancel₀ hc.ne', mul_one]
  /-- Step 2 (mass bounds): the local mass bound applies at the radii $\eta/4$ and
  $\eta/2\le r_0$, so $q(B(z,\eta/4))\ge p_1:=L/N$ and $q(B(z,\eta/2))\ge p_2:=2^dL/N$ for
  every $z\in\mathcal C$. -/
  have h₁ : ∀ z ∈ C, ENNReal.ofReal (L / N) ≤ q (Metric.ball z (η / 4)) := by
    intro z hz
    have h := hmass z hz (η / 4) hη4pos (by linarith)
    rwa [hp₁] at h
  have h₂ : ∀ z ∈ C, ENNReal.ofReal (2 ^ d * (L / N)) ≤ q (Metric.ball z (2 * (η / 4))) := by
    intro z hz
    have h := hmass z hz (2 * (η / 4)) (by linarith) (by linarith)
    rwa [hp₂] at h
  /-- Step 3 (general coverage bound): a maximal $\eta/2$-separated subset of $\mathcal C$
  has at most $1/p_1=N/L$ points and is an $\eta/2$-net; by the union bound the sample fails
  to be an $\eta$-net with probability at most $e^{-Np_2}/p_1$. -/
  have hmain := pi_not_net_le (N := N) q C hη4pos hLN h₁ h₂
  have hη44 : 4 * (η / 4) = η := by ring
  rw [hη44] at hmain
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  /-- Step 4 (numbers): $Np_2=2^dL\ge L$, so $e^{-Np_2}\le e^{-L}=\delta/(2N)$ and
  $e^{-Np_2}/p_1\le\frac{\delta}{2N}\cdot\frac NL=\frac{\delta}{2L}\le\delta$ because
  $L\ge 1/2$. -/
  have hexp : Real.exp (-(N * (2 ^ d * (L / N)))) ≤ δ / (2 * N) := by
    have hNL : (N : ℝ) * (2 ^ d * (L / N)) = 2 ^ d * L :=
      calc (N : ℝ) * (2 ^ d * (L / N)) = 2 ^ d * L * (N / N) := by ring
        _ = 2 ^ d * L := by rw [div_self hN0, mul_one]
    have hpos : (0 : ℝ) < 4 * N / (2 * δ) := div_pos (by linarith) (by linarith)
    calc Real.exp (-(N * (2 ^ d * (L / N)))) ≤ Real.exp (-L) := by
          rw [hNL]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_nonneg (sub_nonneg.2 h2d) hLpos.le]
      _ = δ / (2 * N) := by
          rw [Real.exp_neg, hLdef, Real.exp_log hpos, inv_div,
            div_eq_div_iff (mul_pos four_pos hNpos).ne' (mul_pos two_pos hNpos).ne']
          ring
  rw [div_le_iff₀ hLN]
  calc Real.exp (-(N * (2 ^ d * (L / N)))) ≤ δ / (2 * N) := hexp
    _ ≤ δ * (L / N) := by
        rw [div_le_iff₀ (mul_pos two_pos hNpos)]
        have h : δ * (L / N) * (2 * N) = 2 * δ * L :=
          calc δ * (L / N) * (2 * N) = 2 * δ * L * (N / N) := by ring
            _ = 2 * δ * L := by rw [div_self hN0, mul_one]
        rw [h]
        nlinarith [mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 2 * L - 1)]

end LeanStatProve
