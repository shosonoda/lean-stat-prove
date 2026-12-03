import LeanStatProve.Hier.Setting.Context

/-!
# Sufficient trace counts (`thm:sample-neurips`)

The thresholds of the paper are explicit numbers obtained by solving the right-hand sides of
the success guarantees for the number `N` of training traces. This file states them with
explicit constants: sufficiency of the flat and hierarchical thresholds, the version in
which the graph predictor is priced into the hierarchical threshold, and the ratio of the
thresholds. They are certificates produced by upper bounds, not lower bounds on the number
of traces that a learner needs.
-/

namespace LeanStatProve.Hier

@[blueprint "lem:learning-term-le"
  (statement := /-- If $N\ge\bar N(w;c,a,p,\gamma,L,\delta)$ and the learning curve
    $0\le e\le aN^{-\gamma}$ holds, then the learning term satisfies
    $L\,c\,e^{p}\le\delta/w$. -/)]
theorem learning_term_le_of_threshold {w c a p γ L δ N e : ℝ} (hw : 0 < w) (hc : 0 < c)
    (ha : 0 < a) (hp : 0 < p) (hγ : 0 < γ) (hL : 0 < L) (hδ : 0 < δ)
    (hN : sampleThreshold w c a p γ L δ ≤ N) (he0 : 0 ≤ e) (he : e ≤ a * N ^ (-γ)) :
    L * (c * e ^ p) ≤ δ / w := by
  have hpγ : 0 < p * γ := mul_pos hp hγ
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hB : 0 < w * c * a ^ p * L / δ :=
    div_pos (mul_pos (mul_pos (mul_pos hw hc) hap) hL) hδ
  have hT : 0 < sampleThreshold w c a p γ L δ := by
    unfold sampleThreshold
    exact Real.rpow_pos_of_pos hB _
  have hNpos : 0 < N := lt_of_lt_of_le hT hN
  /-- Raise the threshold bound to the positive power $p\gamma$. -/
  have hTpow :
      (sampleThreshold w c a p γ L δ) ^ (p * γ) = w * c * a ^ p * L / δ := by
    unfold sampleThreshold
    rw [← Real.rpow_mul hB.le]
    have hinv : 1 / (p * γ) * (p * γ) = 1 := by
      field_simp [hpγ.ne']
    rw [hinv, Real.rpow_one]
  have hBN : w * c * a ^ p * L / δ ≤ N ^ (p * γ) := by
    calc
      w * c * a ^ p * L / δ = (sampleThreshold w c a p γ L δ) ^ (p * γ) := hTpow.symm
      _ ≤ N ^ (p * γ) := Real.rpow_le_rpow hT.le hN hpγ.le
  have hbase : w * c * a ^ p * L ≤ N ^ (p * γ) * δ :=
    (div_le_iff₀ hδ).mp hBN
  /-- Bound the powered learning term and simplify the negative real power. -/
  have hepow : e ^ p ≤ a ^ p * (N ^ (p * γ))⁻¹ := by
    calc
      e ^ p ≤ (a * N ^ (-γ)) ^ p := Real.rpow_le_rpow he0 he hp.le
      _ = a ^ p * (N ^ (-γ)) ^ p :=
        Real.mul_rpow ha.le (Real.rpow_pos_of_pos hNpos (-γ)).le
      _ = a ^ p * N ^ (-γ * p) := by
        rw [← Real.rpow_mul hNpos.le]
      _ = a ^ p * (N ^ (p * γ))⁻¹ := by
        rw [show -γ * p = -(p * γ) by ring, Real.rpow_neg hNpos.le]
  have hMpos : 0 < N ^ (p * γ) := Real.rpow_pos_of_pos hNpos _
  have hmain : L * c * a ^ p / N ^ (p * γ) ≤ δ / w := by
    rw [div_le_iff₀ hMpos, div_mul_eq_mul_div, le_div_iff₀ hw]
    calc
      L * c * a ^ p * w = w * c * a ^ p * L := by ring
      _ ≤ N ^ (p * γ) * δ := hbase
      _ = δ * N ^ (p * γ) := by ring
  /-- Multiply the powered learning-curve bound by the positive constants. -/
  calc
    L * (c * e ^ p) ≤ L * (c * (a ^ p * (N ^ (p * γ))⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hepow hc.le) hL.le
    _ = L * c * a ^ p / N ^ (p * γ) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ δ / w := hmain

@[blueprint "thm:sample-flat"
  (statement := /-- \emph{Setting 3, flat threshold.} Assume the flat success guarantee
    $\mathrm{fail}\le L(\eta+c\,e^{p})$, the floor condition $L\eta\le\delta/2$ and the
    learning curve $e\le aN^{-\gamma}$. If
    $N\ge\bar N_{\mathrm{flat}}(\delta):=(2c\,a^{p}L/\delta)^{1/(p\gamma)}$ then
    $\mathrm{fail}\le\delta$. -/)]
theorem flat_sufficient_samples {fail L η c e p a γ δ N : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hp : 0 < p) (hγ : 0 < γ) (hL : 0 < L) (hδ : 0 < δ)
    (hbound : fail ≤ L * (η + c * e ^ p)) (hfloor : L * η ≤ δ / 2) (he0 : 0 ≤ e)
    (hcurve : e ≤ a * N ^ (-γ)) (hN : sampleThreshold 2 c a p γ L δ ≤ N) : fail ≤ δ := by
  /-- The threshold bounds the learning term by half of the failure budget. -/
  have hlearn : L * (c * e ^ p) ≤ δ / 2 := by
    simpa using
      (learning_term_le_of_threshold (w := 2) (N := N) (e := e)
        (by norm_num : (0 : ℝ) < 2) hc ha hp hγ hL hδ hN he0 hcurve)
  /-- The floor and learning bounds together use the full failure budget. -/
  calc
    fail ≤ L * (η + c * e ^ p) := hbound
    _ = L * η + L * (c * e ^ p) := by ring
    _ ≤ δ / 2 + δ / 2 := add_le_add hfloor hlearn
    _ = δ := by ring

@[blueprint "thm:sample-hier"
  (statement := /-- \emph{Setting 3, hierarchical threshold of the paper.} Assume the
    hierarchical success guarantee
    $\mathrm{fail}\le\Delta_{\mathrm{graph}}+\sum_{\tau}L_\tau(\eta_\tau+c_\tau e_\tau^{p_\tau})$,
    the floor condition
    $\Delta_{\mathrm{graph}}+L_{\mathrm{hi}}\eta_{\mathrm{hi}}+L_{\mathrm{lo}}\eta_{\mathrm{lo}}
      \le\delta/2$
    and the learning curves $e_\tau\le a_\tau N^{-\gamma_\tau}$. If
    $N\ge\bar N_{\mathrm{hier}}(\delta):=\max_\tau(4c_\tau a_\tau^{p_\tau}L_\tau/\delta)^{1/(p_\tau\gamma_\tau)}$
    then $\mathrm{fail}\le\delta$. The graph term is assumed to be within the budget; it is
    not solved for $N$. -/)]
theorem hier_sufficient_samples {fail Δg Lhi ηhi chi ehi phi ahi γhi Llo ηlo clo elo plo alo
    γlo δ N : ℝ} (hchi : 0 < chi) (hahi : 0 < ahi) (hphi : 0 < phi) (hγhi : 0 < γhi)
    (hLhi : 0 < Lhi) (hclo : 0 < clo) (halo : 0 < alo) (hplo : 0 < plo) (hγlo : 0 < γlo)
    (hLlo : 0 < Llo) (hδ : 0 < δ)
    (hbound : fail ≤ Δg + Lhi * (ηhi + chi * ehi ^ phi) + Llo * (ηlo + clo * elo ^ plo))
    (hfloor : Δg + Lhi * ηhi + Llo * ηlo ≤ δ / 2) (hehi0 : 0 ≤ ehi)
    (hcurvehi : ehi ≤ ahi * N ^ (-γhi)) (helo0 : 0 ≤ elo) (hcurvelo : elo ≤ alo * N ^ (-γlo))
    (hN : max (sampleThreshold 4 chi ahi phi γhi Lhi δ) (sampleThreshold 4 clo alo plo γlo Llo δ)
      ≤ N) :
    fail ≤ δ := by
  /-- The sample count exceeds the threshold for each policy. -/
  have hNhi : sampleThreshold 4 chi ahi phi γhi Lhi δ ≤ N :=
    le_trans (le_max_left _ _) hN
  have hNlo : sampleThreshold 4 clo alo plo γlo Llo δ ≤ N :=
    le_trans (le_max_right _ _) hN
  /-- Each learning term is bounded by its quarter of the failure budget. -/
  have hhi : Lhi * (chi * ehi ^ phi) ≤ δ / 4 :=
    learning_term_le_of_threshold (w := 4) (by norm_num) hchi hahi hphi hγhi hLhi hδ hNhi
      hehi0 hcurvehi
  have hlo : Llo * (clo * elo ^ plo) ≤ δ / 4 :=
    learning_term_le_of_threshold (w := 4) (by norm_num) hclo halo hplo hγlo hLlo hδ hNlo
      helo0 hcurvelo
  /-- Expand the policy losses and combine the floor and learning budgets. -/
  rw [mul_add, mul_add] at hbound
  linarith

@[blueprint "thm:sample-hier-graph"
  (statement := /-- \emph{Hierarchical threshold with the graph predictor priced in.} Assume
    $\mathrm{fail}\le\zeta+c_{\mathcal M}e_{\mathcal M}^{p_{\mathcal M}}
      +\sum_{\tau}L_\tau(\eta_\tau+c_\tau e_\tau^{p_\tau})$,
    where the graph non-coverage is bounded by a floor $\zeta$ plus a learning term, the
    floor condition $\zeta+L_{\mathrm{hi}}\eta_{\mathrm{hi}}+L_{\mathrm{lo}}\eta_{\mathrm{lo}}
    \le\delta/2$, and learning curves for the graph predictor and both policies. If
    \[
      N\ge\max\Bigl\{\Bigl(\frac{6c_{\mathcal M}a_{\mathcal M}^{p_{\mathcal M}}}{\delta}\Bigr)^{1/(p_{\mathcal M}\gamma_{\mathcal M})},
        \Bigl(\frac{6c_{\mathrm{hi}}a_{\mathrm{hi}}^{p_{\mathrm{hi}}}L_{\mathrm{hi}}}{\delta}\Bigr)^{1/(p_{\mathrm{hi}}\gamma_{\mathrm{hi}})},
        \Bigl(\frac{6c_{\mathrm{lo}}a_{\mathrm{lo}}^{p_{\mathrm{lo}}}L_{\mathrm{lo}}}{\delta}\Bigr)^{1/(p_{\mathrm{lo}}\gamma_{\mathrm{lo}})}\Bigr\}
    \]
    then $\mathrm{fail}\le\delta$. The graph predictor is a decision type with one decision
    per certificate. -/)]
theorem hier_sufficient_samples_graph {fail ζ cg eg pg ag γg Lhi ηhi chi ehi phi ahi γhi Llo
    ηlo clo elo plo alo γlo δ N : ℝ} (hcg : 0 < cg) (hag : 0 < ag) (hpg : 0 < pg)
    (hγg : 0 < γg) (hchi : 0 < chi) (hahi : 0 < ahi) (hphi : 0 < phi) (hγhi : 0 < γhi)
    (hLhi : 0 < Lhi) (hclo : 0 < clo) (halo : 0 < alo) (hplo : 0 < plo) (hγlo : 0 < γlo)
    (hLlo : 0 < Llo) (hδ : 0 < δ)
    (hbound : fail ≤ ζ + cg * eg ^ pg + Lhi * (ηhi + chi * ehi ^ phi)
      + Llo * (ηlo + clo * elo ^ plo))
    (hfloor : ζ + Lhi * ηhi + Llo * ηlo ≤ δ / 2) (heg0 : 0 ≤ eg)
    (hcurveg : eg ≤ ag * N ^ (-γg)) (hehi0 : 0 ≤ ehi) (hcurvehi : ehi ≤ ahi * N ^ (-γhi))
    (helo0 : 0 ≤ elo) (hcurvelo : elo ≤ alo * N ^ (-γlo))
    (hN : max (sampleThreshold 6 cg ag pg γg 1 δ)
      (max (sampleThreshold 6 chi ahi phi γhi Lhi δ) (sampleThreshold 6 clo alo plo γlo Llo δ))
      ≤ N) :
    fail ≤ δ := by
  /-- Extract each individual threshold from the nested maxima. -/
  have hNg : sampleThreshold 6 cg ag pg γg 1 δ ≤ N :=
    le_trans (le_max_left _ _) hN
  have hNpol : max (sampleThreshold 6 chi ahi phi γhi Lhi δ)
      (sampleThreshold 6 clo alo plo γlo Llo δ) ≤ N :=
    le_trans (le_max_right _ _) hN
  have hNhi : sampleThreshold 6 chi ahi phi γhi Lhi δ ≤ N :=
    le_trans (le_max_left _ _) hNpol
  have hNlo : sampleThreshold 6 clo alo plo γlo Llo δ ≤ N :=
    le_trans (le_max_right _ _) hNpol
  /-- Bound the graph and policy learning terms by one sixth of the budget each. -/
  have hg : (1 : ℝ) * (cg * eg ^ pg) ≤ δ / 6 :=
    learning_term_le_of_threshold (show (0 : ℝ) < 6 by norm_num) hcg hag hpg hγg
      (show (0 : ℝ) < 1 by norm_num) hδ hNg heg0 hcurveg
  have hhi : Lhi * (chi * ehi ^ phi) ≤ δ / 6 :=
    learning_term_le_of_threshold (show (0 : ℝ) < 6 by norm_num) hchi hahi hphi hγhi
      hLhi hδ hNhi hehi0 hcurvehi
  have hlo : Llo * (clo * elo ^ plo) ≤ δ / 6 :=
    learning_term_le_of_threshold (show (0 : ℝ) < 6 by norm_num) hclo halo hplo hγlo
      hLlo hδ hNlo helo0 hcurvelo
  /-- The floors and learning terms together fit in the failure budget. -/
  calc
    fail ≤ ζ + cg * eg ^ pg + Lhi * (ηhi + chi * ehi ^ phi)
        + Llo * (ηlo + clo * elo ^ plo) := hbound
    _ = (ζ + Lhi * ηhi + Llo * ηlo) + (1 : ℝ) * (cg * eg ^ pg)
        + Lhi * (chi * ehi ^ phi) + Llo * (clo * elo ^ plo) := by ring
    _ ≤ δ / 2 + δ / 6 + δ / 6 + δ / 6 := by linarith
    _ = δ := by ring

@[blueprint "lem:threshold-ratio-term"
  (statement := /-- Let $\rho,L_{\mathrm f},c,b,L,\delta,\kappa>0$, $L\le M$ and
    $c_{\mathrm f},b_{\mathrm f}\in\mathbb R$. If $\rho\,c\,b\le c_{\mathrm f}b_{\mathrm f}$ then
    \[
      \Bigl(\frac\rho2\cdot\frac{L_{\mathrm f}}{M}\Bigr)^{1/\kappa}
        \Bigl(\frac{4c\,b\,L}{\delta}\Bigr)^{1/\kappa}
        \le\Bigl(\frac{2c_{\mathrm f}b_{\mathrm f}L_{\mathrm f}}{\delta}\Bigr)^{1/\kappa} .
    \]
    This is the comparison of the flat threshold with one of the two hierarchical
    thresholds. -/)]
theorem threshold_ratio_term {ρ cf bf Lf c b L M δ κ : ℝ} (hρ : 0 < ρ) (hLf : 0 < Lf)
    (hc : 0 < c) (hb : 0 < b) (hL : 0 < L) (hLM : L ≤ M) (hδ : 0 < δ) (hκ : 0 < κ)
    (hcomp : ρ * (c * b) ≤ cf * bf) :
    (ρ / 2 * (Lf / M)) ^ (1 / κ) * (4 * c * b * L / δ) ^ (1 / κ)
      ≤ (2 * cf * bf * Lf / δ) ^ (1 / κ) := by
  have hM : 0 < M := lt_of_lt_of_le hL hLM
  have hκ' : 0 ≤ 1 / κ := (one_div_pos.mpr hκ).le
  have h1 : 0 ≤ ρ / 2 * (Lf / M) :=
    (mul_pos (div_pos hρ (by norm_num)) (div_pos hLf hM)).le
  have h2 : 0 ≤ 4 * c * b * L / δ :=
    (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hc) hb) hL) hδ).le
  /-- Step 1. Merge the two powers and use the monotonicity of $t\mapsto t^{1/\kappa}$. -/
  rw [← Real.mul_rpow h1 h2]
  refine Real.rpow_le_rpow (mul_nonneg h1 h2) ?_ hκ'
  /-- Step 2. The bases are compared by $L/M\le 1$ and the comparability of the constants. -/
  have hLM' : L / M ≤ 1 := (div_le_one hM).mpr hLM
  have hcoef : 0 ≤ 2 * (ρ * (c * b)) * Lf / δ :=
    (div_pos (mul_pos (mul_pos (by norm_num) (mul_pos hρ (mul_pos hc hb))) hLf) hδ).le
  have hnum : 2 * (ρ * (c * b)) * Lf ≤ 2 * cf * bf * Lf := by
    have h := mul_le_mul_of_nonneg_left hcomp (mul_pos (by norm_num : (0 : ℝ) < 2) hLf).le
    linarith
  calc
    ρ / 2 * (Lf / M) * (4 * c * b * L / δ) = 2 * (ρ * (c * b)) * Lf / δ * (L / M) := by ring
    _ ≤ 2 * (ρ * (c * b)) * Lf / δ * 1 := mul_le_mul_of_nonneg_left hLM' hcoef
    _ = 2 * (ρ * (c * b)) * Lf / δ := mul_one _
    _ ≤ 2 * cf * bf * Lf / δ := (div_le_div_iff_of_pos_right hδ).mpr hnum

-- The hypotheses `hcf : 0 < cf` and `haf : 0 < af` of the paper's statement are not needed:
-- the comparability hypotheses already give `0 < cf * af ^ pf`, which is all that is used.
set_option linter.unusedVariables false in
@[blueprint "thm:sample-neurips"
  (statement := /-- \emph{Setting 3: ratio of the sufficient trace counts.} Assume the common
    exponent $p_{\mathrm{flat}}\gamma_{\mathrm{flat}}=p_{\mathrm{hi}}\gamma_{\mathrm{hi}}
    =p_{\mathrm{lo}}\gamma_{\mathrm{lo}}=\kappa>0$ and comparable constants in the sense
    $c_{\mathrm{flat}}a_{\mathrm{flat}}^{p_{\mathrm{flat}}}\ge\rho\,c_\tau a_\tau^{p_\tau}$ for
    $\tau\in\{\mathrm{hi},\mathrm{lo}\}$ with some $\rho>0$. Then the explicit thresholds
    satisfy
    \[
      \frac{\bar N_{\mathrm{flat}}(\delta)}{\bar N_{\mathrm{hier}}(\delta)}
        \ge\Bigl(\frac\rho2\cdot\frac{L_{\mathrm{flat}}}{\max\{L_{\mathrm{hi}},L_{\mathrm{lo}}\}}\Bigr)^{1/\kappa} .
    \]
    This is an identity about two upper-bound certificates. -/)]
theorem threshold_ratio {cf af pf γf Lf chi ahi phi γhi Lhi clo alo plo γlo Llo δ κ ρ : ℝ}
    (hcf : 0 < cf) (haf : 0 < af) (hLf : 0 < Lf) (hchi : 0 < chi) (hahi : 0 < ahi)
    (hLhi : 0 < Lhi) (hclo : 0 < clo) (halo : 0 < alo) (hLlo : 0 < Llo) (hδ : 0 < δ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hf : pf * γf = κ) (hhi : phi * γhi = κ) (hlo : plo * γlo = κ)
    (hcomp_hi : ρ * (chi * ahi ^ phi) ≤ cf * af ^ pf)
    (hcomp_lo : ρ * (clo * alo ^ plo) ≤ cf * af ^ pf) :
    (ρ / 2 * (Lf / max Lhi Llo)) ^ (1 / κ)
      ≤ sampleThreshold 2 cf af pf γf Lf δ
        / max (sampleThreshold 4 chi ahi phi γhi Lhi δ)
            (sampleThreshold 4 clo alo plo γlo Llo δ) := by
  have hahip : 0 < ahi ^ phi := Real.rpow_pos_of_pos hahi phi
  have halop : 0 < alo ^ plo := Real.rpow_pos_of_pos halo plo
  /-- Step 1. The three thresholds are powers with the common exponent $1/\kappa$. -/
  unfold sampleThreshold
  rw [hf, hhi, hlo]
  have hxhi : 0 < (4 * chi * ahi ^ phi * Lhi / δ) ^ (1 / κ) :=
    Real.rpow_pos_of_pos
      (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hchi) hahip) hLhi) hδ) _
  /-- Step 2. Each hierarchical threshold, multiplied by the claimed ratio, is at most the
  flat threshold (`threshold\_ratio\_term`). -/
  have hterm_hi :
      (ρ / 2 * (Lf / max Lhi Llo)) ^ (1 / κ) * (4 * chi * ahi ^ phi * Lhi / δ) ^ (1 / κ)
        ≤ (2 * cf * af ^ pf * Lf / δ) ^ (1 / κ) :=
    threshold_ratio_term hρ hLf hchi hahip hLhi (le_max_left _ _) hδ hκ hcomp_hi
  have hterm_lo :
      (ρ / 2 * (Lf / max Lhi Llo)) ^ (1 / κ) * (4 * clo * alo ^ plo * Llo / δ) ^ (1 / κ)
        ≤ (2 * cf * af ^ pf * Lf / δ) ^ (1 / κ) :=
    threshold_ratio_term hρ hLf hclo halop hLlo (le_max_right _ _) hδ hκ hcomp_lo
  /-- Step 3. Multiply out the positive maximum and treat the two cases of the maximum. -/
  rw [le_div_iff₀ (lt_max_of_lt_left hxhi)]
  rcases le_total ((4 * chi * ahi ^ phi * Lhi / δ) ^ (1 / κ))
      ((4 * clo * alo ^ plo * Llo / δ) ^ (1 / κ)) with h | h
  · rw [max_eq_right h]
    exact hterm_lo
  · rw [max_eq_left h]
    exact hterm_hi

@[blueprint "thm:sample-exponential"
  (statement := /-- \emph{Exponential ratio for the cut family.} With the decision counts of
    the cut family, $L_{\mathrm{flat}}=2^d\ell+2^d-1$, $L_{\mathrm{hi}}=2d$ and
    $L_{\mathrm{lo}}=\ell$ ($\ell\ge 1$), the ratio of the thresholds of the previous
    theorem is at least
    $\bigl(\tfrac\rho2\cdot\tfrac{2^d}{2d+1}\bigr)^{1/\kappa}$, which grows exponentially in
    the depth $d$ for fixed $\kappa$ and $\rho$. -/)]
theorem threshold_ratio_cut {cf af pf γf chi ahi phi γhi clo alo plo γlo δ κ ρ : ℝ}
    (ℓ d : ℕ) (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d) (hcf : 0 < cf) (haf : 0 < af) (hchi : 0 < chi)
    (hahi : 0 < ahi) (hclo : 0 < clo) (halo : 0 < alo) (hδ : 0 < δ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hf : pf * γf = κ) (hhi : phi * γhi = κ) (hlo : plo * γlo = κ)
    (hcomp_hi : ρ * (chi * ahi ^ phi) ≤ cf * af ^ pf)
    (hcomp_lo : ρ * (clo * alo ^ plo) ≤ cf * af ^ pf) :
    (ρ / 2 * ((2 : ℝ) ^ d / (2 * d + 1))) ^ (1 / κ)
      ≤ sampleThreshold 2 cf af pf γf ((2 : ℝ) ^ d * ℓ + 2 ^ d - 1) δ
        / max (sampleThreshold 4 chi ahi phi γhi (2 * d) δ)
            (sampleThreshold 4 clo alo plo γlo ℓ δ) := by
  have hℓ' : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have h2dpos : (0 : ℝ) < (2 : ℝ) ^ d := lt_of_lt_of_le one_pos h2d
  have h2dℓ : (1 : ℝ) ≤ (2 : ℝ) ^ d * (ℓ : ℝ) :=
    one_le_mul_of_one_le_of_one_le h2d hℓ'
  have hLf : (0 : ℝ) < (2 : ℝ) ^ d * (ℓ : ℝ) + (2 : ℝ) ^ d - 1 := by linarith
  have hLhi : (0 : ℝ) < 2 * (d : ℝ) := by linarith
  have hLlo : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hden : (0 : ℝ) < 2 * (d : ℝ) + 1 := by linarith
  /-- Step 1. Apply the ratio theorem with the decision counts of the cut family. -/
  have hmain :
      (ρ / 2 *
          (((2 : ℝ) ^ d * (ℓ : ℝ) + (2 : ℝ) ^ d - 1) / max (2 * (d : ℝ)) (ℓ : ℝ))) ^ (1 / κ)
        ≤ sampleThreshold 2 cf af pf γf ((2 : ℝ) ^ d * (ℓ : ℝ) + (2 : ℝ) ^ d - 1) δ
          / max (sampleThreshold 4 chi ahi phi γhi (2 * (d : ℝ)) δ)
              (sampleThreshold 4 clo alo plo γlo (ℓ : ℝ) δ) :=
    threshold_ratio hcf haf hLf hchi hahi hLhi hclo halo hLlo hδ hκ hρ hf hhi hlo hcomp_hi
      hcomp_lo
  refine le_trans ?_ hmain
  /-- Step 2. By monotonicity it suffices to compare the ratios of the decision counts. -/
  have hmax_pos : (0 : ℝ) < max (2 * (d : ℝ)) (ℓ : ℝ) := lt_max_of_lt_left hLhi
  have hbase : (0 : ℝ) ≤ ρ / 2 * ((2 : ℝ) ^ d / (2 * (d : ℝ) + 1)) :=
    (mul_pos (div_pos hρ (by norm_num)) (div_pos h2dpos hden)).le
  refine Real.rpow_le_rpow hbase ?_ (one_div_pos.mpr hκ).le
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hρ (by norm_num)).le
  /-- Step 3. $\max\{2d,\ell\}\le(2d+1)\ell$ and $L_{\mathrm{flat}}\ge 2^d\ell$. -/
  have hdℓ : (0 : ℝ) ≤ (d : ℝ) * ((ℓ : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  have hdℓ' : (0 : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) := mul_nonneg (by linarith) (by linarith)
  have hmax_le : max (2 * (d : ℝ)) (ℓ : ℝ) ≤ (2 * (d : ℝ) + 1) * (ℓ : ℝ) :=
    max_le (by nlinarith) (by nlinarith)
  rw [div_le_div_iff₀ hden hmax_pos]
  calc
    (2 : ℝ) ^ d * max (2 * (d : ℝ)) (ℓ : ℝ)
        ≤ (2 : ℝ) ^ d * ((2 * (d : ℝ) + 1) * (ℓ : ℝ)) :=
      mul_le_mul_of_nonneg_left hmax_le h2dpos.le
    _ = (2 : ℝ) ^ d * (ℓ : ℝ) * (2 * (d : ℝ) + 1) := by ring
    _ ≤ ((2 : ℝ) ^ d * (ℓ : ℝ) + (2 : ℝ) ^ d - 1) * (2 * (d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hden.le

end LeanStatProve.Hier
