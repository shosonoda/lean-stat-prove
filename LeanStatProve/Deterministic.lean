import LeanStatProve.Main
import LeanStatProve.Regret.General

/-!
# Strengthenings specific to the deterministic setting (beyond the paper)

Because the verifier is deterministic and `V^*` is the optimal value, `Q_t^*` takes values in
`{0, 1}`. Consequently:

* a `{0,1}`-valued function is Lipschitz iff its two level sets are separated;
* rollout labels with conditional mean `Q_t^*` are almost surely equal to `Q_t^*`, so the
  rollout-noise term of the regression bound can be dropped;
* the margin condition holds automatically with `C_Δ = 1` for every `β ≥ 0`;
* if the (noise-free) value-estimation error is below `1/2` at every depth, the learned
  greedy prover is exactly optimal: `SP^π̂ = SP^*`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace LeanStatProve

section Binary

variable {Z : Type*}

@[blueprint "prop:lipschitz-binary"
  (statement := /-- \emph{Lipschitz means separated.} Let $f$ take values in $\{0,1\}$ on
    $\mathcal C$. Then $f$ is $L$-Lipschitz on $\mathcal C$ if and only if any two points of
    $\mathcal C$ with different values are at distance at least $1/L$, i.e.
    $1\le L\,d(z,z')$ whenever $f(z)\ne f(z')$. -/)]
theorem lipschitzOnWith_binary_iff [PseudoMetricSpace Z] (C : Set Z) (f : Z → ℝ) (L : ℝ≥0)
    (hf : ∀ z ∈ C, f z = 0 ∨ f z = 1) :
    LipschitzOnWith L f C ↔ ∀ z ∈ C, ∀ z' ∈ C, f z ≠ f z' → 1 ≤ (L : ℝ) * dist z z' := by
  /-- Different values of a `{0, 1}`-valued function are at distance one. -/
  have hdist : ∀ z ∈ C, ∀ z' ∈ C, f z ≠ f z' → dist (f z) (f z') = 1 := by
    intro z hz z' hz' hne
    rcases hf z hz with hz0 | hz1 <;> rcases hf z' hz' with hz'0 | hz'1
    · exact (hne (hz0.trans hz'0.symm)).elim
    · norm_num [hz0, hz'1, Real.dist_eq]
    · norm_num [hz1, hz'0, Real.dist_eq]
    · exact (hne (hz1.trans hz'1.symm)).elim
  constructor
  · intro h
    rw [lipschitzOnWith_iff_dist_le_mul] at h
    intro z hz z' hz' hne
    /-- Rewriting the value distance in the Lipschitz inequality gives separation. -/
    have h' := h z hz z' hz'
    rw [hdist z hz z' hz' hne] at h'
    exact h'
  · intro h
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz z' hz'
    /-- Equal values give zero distance; unequal values use the separation hypothesis. -/
    by_cases heq : f z = f z'
    · rw [heq, dist_self]
      exact mul_nonneg (by positivity) dist_nonneg
    · rw [hdist z hz z' hz' heq]
      exact h z hz z' hz' heq

@[blueprint "lem:label-binary"
  (statement := /-- \emph{Labels of a binary target are deterministic.} Let $K$ be a
    rollout-label kernel for $Q$ on $\mathcal C$ and let $z\in\mathcal C$ with
    $Q(z)\in\{0,1\}$. Then every label equals $Q(z)$ almost surely under $K(z)$. -/)]
theorem IsLabelKernel.ae_eq_of_binary [MeasurableSpace Z] {m : ℕ}
    {K : Kernel Z (Fin m → ℝ)} {Q : Z → ℝ} {C : Set Z} (hK : IsLabelKernel K Q C)
    {z : Z} (hz : z ∈ C) (hQ : Q z = 0 ∨ Q z = 1) (j : Fin m) :
    ∀ᵐ y ∂K z, y j = Q z := by
  have := hK.markov
  -- The label `y ↦ y j` is measurable, a.e. in `[0,1]`, hence integrable.
  have hmeas : Measurable fun y : Fin m → ℝ => y j := measurable_pi_apply j
  have hrange : ∀ᵐ y ∂K z, y j ∈ Icc (0 : ℝ) 1 := hK.range z hz j
  have hnonneg : ∀ᵐ y ∂K z, 0 ≤ y j := hrange.mono fun y hy => hy.1
  have hle : ∀ᵐ y ∂K z, y j ≤ 1 := hrange.mono fun y hy => hy.2
  have hint : Integrable (fun y : Fin m → ℝ => y j) (K z) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
      (hrange.mono fun y hy => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
  rcases hQ with hQ0 | hQ1
  · -- If `Q z = 0`, the nonnegative label has zero integral, hence vanishes a.e.
    have hzero : ∫ y, y j ∂K z = 0 := by rw [hK.mean z hz j, hQ0]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero
    filter_upwards [hae] with y hy
    rw [hQ0]
    exact hy
  · -- If `Q z = 1`, apply the same to `1 - y j`, whose integral is `1 - 1 = 0`.
    have h1 : ∫ _ : Fin m → ℝ, (1 : ℝ) ∂K z = 1 := by
      rw [integral_const]
      simp
    have hzero : ∫ y, (1 - y j) ∂K z = 0 := by
      rw [integral_sub (integrable_const (1 : ℝ)) hint, h1, hK.mean z hz j, hQ1]
      ring
    have hnonneg' : ∀ᵐ y ∂K z, 0 ≤ 1 - y j := hle.mono fun y hy => by linarith
    have hint' : Integrable (fun y : Fin m → ℝ => 1 - y j) (K z) :=
      (integrable_const (1 : ℝ)).sub hint
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg' hint').mp hzero
    filter_upwards [hae] with y hy
    have hy1 : y j = 1 := by
      have hy' : 1 - y j = 0 := hy
      linarith
    rw [hy1, hQ1]

@[blueprint "thm:regression-noiseless"
  (statement := /-- \emph{Uniform regression error without rollout noise.} Under the
    depth-wise conditions of the offline value-learning model for a target $Q$ that takes
    values in $\{0,1\}$ on $\mathcal C$, with probability at least $1-\delta$ every
    $\xi$-approximate minimax regression estimator satisfies
    \[
      \|\widehat Q-Q\|_{L_\infty(\mathcal C)}\le
      \varepsilon_{\mathrm{app}}
      +C_{\mathrm{cov}}(L_H+L_Q)c^{-1/d}\Bigl(\frac{\log(2N/\delta)}{N}\Bigr)^{1/d}+\xi ,
    \]
    for any number $m\ge 1$ of labels per query. -/)]
theorem uniform_regression_noiseless [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (M : DepthModel Z) (Q : Z → ℝ) (hM : M.Valid Q)
    (hbin : ∀ z ∈ M.C, Q z = 0 ∨ Q z = 1) :
    M.law {ω | ¬ ∀ hhat : Z → ℝ, IsApproxMinimax M.H M.ξ hhat ω →
        ∀ z ∈ M.C, |hhat z - Q z| ≤ M.epsNoiseless Q}
      ≤ ENNReal.ofReal M.δ := by
  have := hM.prob
  have := hM.label.markov
  have hlaw : M.law = Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K := rfl
  rw [hlaw]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = covRadius M.c M.d M.N (2 * M.δ) := ⟨_, rfl⟩
  have heps : M.epsNoiseless Q =
      epsApp M.H Q M.C + (M.LH + M.LQ) * η + M.ξ := by
    rw [hη]
    rfl
  have hNpos : (0 : ℝ) < M.N := Nat.cast_pos.2 hM.N_pos
  have hδpos : (0 : ℝ) < M.δ := hM.δ_pos
  /-- The covering radius at confidence $\delta$ controls the one at $2\delta$. -/
  have hle : 4 * (M.N : ℝ) / (2 * M.δ) ≤ 4 * M.N / M.δ := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hδpos) hδpos]
    nlinarith [mul_nonneg hNpos.le hδpos.le]
  have hLpos : 0 < Real.log (4 * (M.N : ℝ) / (2 * M.δ)) := by
    have h := half_lt_log_div (N := M.N) (δ := M.δ) hM.N_pos hM.δ_pos hM.δ_lt_one
    linarith
  have hlog : Real.log (4 * (M.N : ℝ) / (2 * M.δ)) ≤
      Real.log (4 * M.N / M.δ) :=
    Real.log_le_log
      (div_pos (mul_pos (by norm_num) hNpos) (mul_pos (by norm_num) hδpos)) hle
  have hdiv : Real.log (4 * (M.N : ℝ) / (2 * M.δ)) / M.N ≤
      Real.log (4 * M.N / M.δ) / M.N := by
    gcongr
  have hrpow : (Real.log (4 * (M.N : ℝ) / (2 * M.δ)) / M.N) ^ (1 / M.d) ≤
      (Real.log (4 * M.N / M.δ) / M.N) ^ (1 / M.d) :=
    Real.rpow_le_rpow (div_nonneg hLpos.le hNpos.le) hdiv (one_div_pos.2 hM.d_pos).le
  have hcovrad : covRadius M.c M.d M.N (2 * M.δ) ≤ covRadius M.c M.d M.N M.δ := by
    unfold covRadius
    exact mul_le_mul_of_nonneg_left hrpow
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hM.c_pos.le _))
  /-- Binary labels are almost surely constant, so their empirical average is exact. -/
  obtain ⟨Qt, hQt, hEq⟩ := hM.lipQ.extend_real
  have hQtm : Measurable Qt := hQt.continuous.measurable
  have hlm : Measurable (fun y : Fin M.m → ℝ => labelMean y) := by
    unfold labelMean
    fun_prop
  have hSm : MeasurableSet {p : Z × (Fin M.m → ℝ) | labelMean p.2 ≠ Qt p.1} := by
    have hlt : MeasurableSet {p : Z × (Fin M.m → ℝ) | labelMean p.2 < Qt p.1} :=
      measurableSet_lt (hlm.comp measurable_snd) (hQtm.comp measurable_fst)
    have hgt : MeasurableSet {p : Z × (Fin M.m → ℝ) | Qt p.1 < labelMean p.2} :=
      measurableSet_lt (hQtm.comp measurable_fst) (hlm.comp measurable_snd)
    have heqset : {p : Z × (Fin M.m → ℝ) | labelMean p.2 ≠ Qt p.1} =
        {p | labelMean p.2 < Qt p.1} ∪ {p | Qt p.1 < labelMean p.2} := by
      ext p
      change labelMean p.2 ≠ Qt p.1 ↔
        labelMean p.2 < Qt p.1 ∨ Qt p.1 < labelMean p.2
      constructor
      · exact lt_or_gt_of_ne
      · rintro (h | h)
        · exact ne_of_lt h
        · exact ne_of_gt h
    rw [heqset]
    exact hlt.union hgt
  have hbad0 : (M.q ⊗ₘ M.K) {p : Z × (Fin M.m → ℝ) |
      labelMean p.2 ≠ Qt p.1} = 0 := by
    rw [Measure.compProd_apply hSm]
    have hae : ∀ᵐ z ∂M.q, M.K z (Prod.mk z ⁻¹' {p : Z × (Fin M.m → ℝ) |
        labelMean p.2 ≠ Qt p.1}) = 0 := by
      filter_upwards [mem_ae_iff.2 hM.supp] with z hz
      have hall : ∀ᵐ y ∂M.K z, ∀ j, y j = Q z :=
        ae_all_iff.2 fun j => IsLabelKernel.ae_eq_of_binary hM.label hz (hbin z hz) j
      have hlabel : ∀ᵐ y ∂M.K z, labelMean y = Qt z := by
        filter_upwards [hall] with y hy
        have hsum : (∑ j, y j) = (M.m : ℝ) * Q z := by
          simp [hy, nsmul_eq_mul]
        have hm : (M.m : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt hM.m_pos)
        rw [← hEq hz]
        unfold labelMean
        rw [hsum]
        apply (div_eq_iff hm).2
        ring
      change M.K z {y : Fin M.m → ℝ | labelMean y ≠ Qt z} = 0
      exact ae_iff.mp hlabel
    refine le_antisymm ?_ bot_le
    calc
      _ ≤ ∫⁻ _z : Z, (0 : ℝ≥0∞) ∂M.q :=
        lintegral_mono_ae (hae.mono fun _ hz => hz.le)
      _ = 0 := by simp
  have hsubQ : {p : Z × (Fin M.m → ℝ) | labelMean p.2 ≠ Q p.1} ⊆
      {p | labelMean p.2 ≠ Qt p.1} ∪ Prod.fst ⁻¹' M.Cᶜ := by
    intro p hp
    by_cases hpC : p.1 ∈ M.C
    · left
      change labelMean p.2 ≠ Q p.1 at hp
      change labelMean p.2 ≠ Qt p.1
      simpa only [hEq hpC] using hp
    · right
      exact hpC
  have hsingle : (M.q ⊗ₘ M.K) {p : Z × (Fin M.m → ℝ) |
      labelMean p.2 ≠ Q p.1} = 0 := by
    apply measure_mono_null hsubQ
    refine le_antisymm ?_ bot_le
    calc
      _ ≤ (M.q ⊗ₘ M.K) {p : Z × (Fin M.m → ℝ) | labelMean p.2 ≠ Qt p.1}
          + (M.q ⊗ₘ M.K) (Prod.fst ⁻¹' M.Cᶜ) := measure_union_le _ _
      _ = 0 := by
        rw [hbad0, compProd_fst_preimage_null M.q M.K hM.supp, add_zero]
  /-- On the good event, apply the deterministic regression bound with zero label noise. -/
  have hsub : {ω : Sample Z M.N M.m | ¬ ∀ hhat : Z → ℝ,
        IsApproxMinimax M.H M.ξ hhat ω →
        ∀ z ∈ M.C, |hhat z - Q z| ≤ M.epsNoiseless Q}
      ⊆ {ω | ∃ i, ω i ∈ Prod.fst ⁻¹' M.Cᶜ}
        ∪ {ω | ¬ ∀ z ∈ M.C, ∃ i, dist z (ω i).1 < η}
        ∪ {ω | ∃ i, ω i ∈ {p : Z × (Fin M.m → ℝ) |
            labelMean p.2 ≠ Q p.1}} := by
    intro ω hω
    by_contra hnot
    have h1 : ∀ i, (ω i).1 ∈ M.C := fun i => by
      by_contra hi
      exact hnot (Or.inl (Or.inl ⟨i, hi⟩))
    have h2 : ∀ z ∈ M.C, ∃ i, dist z (ω i).1 < η := by
      by_contra h
      exact hnot (Or.inl (Or.inr h))
    have h3 : ∀ i, |labelMean (ω i).2 - Q (ω i).1| ≤ (0 : ℝ) := fun i => by
      have heq : labelMean (ω i).2 = Q (ω i).1 := by
        by_contra hi
        exact hnot (Or.inr ⟨i, hi⟩)
      rw [heq]
      simp
    refine hω fun hhat hmin => ?_
    rw [heps]
    simpa using (regression_deterministic M.C M.H Q M.LQ M.LH η 0 M.ξ
      hM.lipQ hM.rangeQ hM.lipH hM.rangeH ω h1 h2 h3 hhat hmin)
  have hB1 : (Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
      {ω | ∃ i, ω i ∈ Prod.fst ⁻¹' M.Cᶜ} ≤ 0 := by
    have h := pi_exists_mem_le (ι := Fin M.N) (M.q ⊗ₘ M.K) (Prod.fst ⁻¹' M.Cᶜ)
    rw [compProd_fst_preimage_null M.q M.K hM.supp, mul_zero] at h
    exact h
  /-- Coverage is applied with the full confidence parameter $\delta$. -/
  have hB2 : (Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
      {ω | ¬ ∀ z ∈ M.C, ∃ i, dist z (ω i).1 < η} ≤ ENNReal.ofReal M.δ := by
    have hfst : (M.q ⊗ₘ M.K).map Prod.fst = M.q := Measure.fst_compProd M.q M.K
    have hmap := Measure.pi_map_pi (μ := fun _ : Fin M.N => M.q ⊗ₘ M.K)
      (f := fun _ => (Prod.fst : Z × (Fin M.m → ℝ) → Z))
      (hμ := fun _ => by rw [hfst]; infer_instance) (fun _ => measurable_fst.aemeasurable)
    simp only [hfst] at hmap
    have hcov := coverage M.q M.C hM.c_pos hM.d_pos hM.N_pos hM.δ_pos hM.δ_lt_one
      hM.mass (hcovrad.trans hM.radius_le)
    rw [← hη] at hcov
    have hf : Measurable fun (ω : Sample Z M.N M.m) (i : Fin M.N) => (ω i).1 :=
      Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
    have hle := Measure.le_map_apply (μ := Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
      hf.aemeasurable {ω' : Fin M.N → Z | ¬ ∀ z ∈ M.C, ∃ i, dist z (ω' i) < η}
    rw [hmap] at hle
    exact hle.trans hcov
  have hB3 : (Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
      {ω | ∃ i, ω i ∈ {p : Z × (Fin M.m → ℝ) | labelMean p.2 ≠ Q p.1}} ≤ 0 := by
    have h := pi_exists_mem_le (ι := Fin M.N) (M.q ⊗ₘ M.K)
      {p : Z × (Fin M.m → ℝ) | labelMean p.2 ≠ Q p.1}
    rw [hsingle, mul_zero] at h
    exact h
  calc
    (Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
        {ω | ¬ ∀ hhat : Z → ℝ, IsApproxMinimax M.H M.ξ hhat ω →
          ∀ z ∈ M.C, |hhat z - Q z| ≤ M.epsNoiseless Q}
      ≤ (Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
          ({ω | ∃ i, ω i ∈ Prod.fst ⁻¹' M.Cᶜ}
            ∪ {ω | ¬ ∀ z ∈ M.C, ∃ i, dist z (ω i).1 < η}
            ∪ {ω | ∃ i, ω i ∈ {p : Z × (Fin M.m → ℝ) |
                labelMean p.2 ≠ Q p.1}}) := measure_mono hsub
    _ ≤ 0 + ENNReal.ofReal M.δ + 0 :=
      (measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add hB1 hB2)) hB3)
    _ = ENNReal.ofReal M.δ := by simp

end Binary

namespace VerifierSystem

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (S : VerifierSystem X A)

omit [MeasurableSpace A] in
@[blueprint "prop:margin-automatic"
  (statement := /-- \emph{The margin condition is automatic.} In the deterministic setting
    the action gap $\Delta_t$ of $Q_t^*$ takes values in $[1,\infty]$, so the margin condition
    $O_s^{\pi}(\Delta_t\le u)\le C_\Delta u^\beta$ holds with $C_\Delta=1$ for every
    $\beta\ge 0$, every policy and every candidate sets. -/)]
theorem marginCondition_qstar (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X)
    [IsProbabilityMeasure q₀] (C : ℕ → Set (X × A)) (β : ℝ) (hβ : 0 ≤ β) :
    S.MarginCondition π B q₀ C 1 β := by
  intro s _ _ u _
  /-- Step 1: the gap is at least $1$. If a candidate $b$ is strictly suboptimal, then
  $Q_t^*(x,b)=0$ and the best candidate value is $1$, because $Q_t^*$ is $\{0,1\}$-valued. -/
  have hgap : ∀ x, (1 : ℝ≥0∞) ≤ actionGap (S.Qstar (B - s + 1)) (C (B - s + 1)) x := by
    intro x
    unfold actionGap
    refine le_iInf fun b => le_iInf fun _ => le_iInf fun hlt => ?_
    have hbdd : BddAbove (Set.range fun a : slice (C (B - s + 1)) x =>
        S.Qstar (B - s + 1) (x, (a : A))) :=
      ⟨1, by rintro _ ⟨a, rfl⟩; exact S.qstar_le_one _ _⟩
    have hσ1 : (⨆ a : slice (C (B - s + 1)) x, S.Qstar (B - s + 1) (x, (a : A))) ≤ 1 :=
      Real.iSup_le (fun a => S.qstar_le_one _ _) zero_le_one
    have hb0 : S.Qstar (B - s + 1) (x, b) = 0 := by
      rcases S.qstar_eq_zero_or_one (B - s + 1) (x, b) with h | h
      · exact h
      · rw [h] at hlt
        exact absurd hσ1 (not_le.mpr hlt)
    have hσ1' : 1 ≤ ⨆ a : slice (C (B - s + 1)) x, S.Qstar (B - s + 1) (x, (a : A)) := by
      by_contra hlt1
      have hlt1' := not_le.mp hlt1
      have h0 : (⨆ a : slice (C (B - s + 1)) x, S.Qstar (B - s + 1) (x, (a : A))) ≤ 0 := by
        refine Real.iSup_le (fun a => ?_) le_rfl
        rcases S.qstar_eq_zero_or_one (B - s + 1) (x, (a : A)) with h | h
        · exact h.le
        · have h' : S.Qstar (B - s + 1) (x, (a : A)) ≤
              ⨆ a : slice (C (B - s + 1)) x, S.Qstar (B - s + 1) (x, (a : A)) :=
            le_ciSup hbdd a
          rw [h] at h'
          exact absurd h' (not_le.mpr hlt1')
      rw [hb0] at hlt
      exact absurd h0 (not_le.mpr hlt)
    rw [hb0, sub_zero]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hσ1'
  by_cases hu1 : u < 1
  · /-- Step 2: for $u<1$ the event $\{\Delta_t\le u\}$ is empty. -/
    have hempty : {x | actionGap (S.Qstar (B - s + 1)) (C (B - s + 1)) x
        ≤ ENNReal.ofReal u} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have hx' : actionGap (S.Qstar (B - s + 1)) (C (B - s + 1)) x ≤ ENNReal.ofReal u := hx
      have h1 : ENNReal.ofReal u < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hu1
      exact absurd ((hgap x).trans hx') (not_le.mpr h1)
    rw [hempty, measure_empty]
    exact bot_le
  · /-- Step 3: for $u\ge 1$ we have $u^\beta\ge 1$, and the occupancy law has total mass
    at most $1$. -/
    have hpow : (1 : ℝ) ≤ 1 * u ^ β := by
      rw [one_mul]
      exact Real.one_le_rpow (not_lt.mp hu1) hβ
    have hcond : ProbabilityTheory.cond q₀ {x | (s : ℕ∞) ≤ S.hit π B x} Set.univ ≤ 1 := by
      simp only [ProbabilityTheory.cond, Measure.smul_apply,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
      by_cases h0 : q₀ {x | (s : ℕ∞) ≤ S.hit π B x} = 0
      · simp [h0]
      · exact (ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)).le
    have hmass : S.occupancy π B q₀ s Set.univ ≤ 1 := by
      unfold occupancy
      by_cases hf : AEMeasurable (S.traj π B (s - 1))
          (ProbabilityTheory.cond q₀ {x | (s : ℕ∞) ≤ S.hit π B x})
      · rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ]
        exact hcond
      · rw [Measure.map, dite_eq_right hf]
        split_ifs <;> simp
    calc S.occupancy π B q₀ s {x | actionGap (S.Qstar (B - s + 1)) (C (B - s + 1)) x
          ≤ ENNReal.ofReal u}
        ≤ S.occupancy π B q₀ s Set.univ := measure_mono (Set.subset_univ _)
      _ ≤ 1 := hmass
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (1 * u ^ β) := ENNReal.ofReal_le_ofReal hpow

@[blueprint "thm:main-exact"
  (statement := /-- \emph{Exact optimality of the learned prover} (strengthening of the main
    theorem in the deterministic setting). Under the assumptions of the main theorem, with
    probability at least $1-\sum_{t=1}^B\delta_t$ the following holds for all
    $\xi_t$-approximate minimax regression estimators and every measurable greedy policy
    $\hat\pi$ with candidate retention on its relevant states: the occupancy-sensitive bound
    holds with the noise-free errors
    $\varepsilon^\circ_t=\varepsilon_{\mathrm{app},t}
      +C_{\mathrm{cov}}(L_{H,t}+L_{Q,t})c_t^{-1/d_t}(\log(2N_t/\delta_t)/N_t)^{1/d_t}+\xi_t$,
    \[
      \mathrm{SP}_B^{\hat\pi}(q_0)\ \ge\ \mathrm{SP}_B^*(q_0)
      -\sum_{s=1}^B\mathbb P_{q_0}^{\hat\pi}(T_{\mathsf G}\ge s)\,
        \mathbf 1[\varepsilon^\circ_{B-s+1}\ge 1/2],
    \]
    and if $\varepsilon^\circ_t<1/2$ for all $t=1,\dots,B$ then
    $\mathrm{SP}_B^{\hat\pi}(q_0)=\mathrm{SP}_B^*(q_0)$. -/)]
theorem main_theorem_exact [PseudoMetricSpace X] [PseudoMetricSpace A]
    [OpensMeasurableSpace (X × A)]
    (hF : Measurable fun z : X × A => S.step z.1 z.2) (hG : MeasurableSet S.solved)
    (B : ℕ) (hV : MeasurableSet {x | S.Reach B x})
    (q₀ : Measure X) [IsProbabilityMeasure q₀]
    (M : ℕ → DepthModel (X × A))
    (hM : ∀ t, 1 ≤ t → t ≤ B → (M t).Valid (S.Qstar t))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : ∀ t, Ω → Sample (X × A) (M t).N (M t).m)
    (hD : ∀ t, 1 ≤ t → t ≤ B → AEMeasurable (D t) P ∧ P.map (D t) = (M t).law) :
    P {ω | ¬ ∀ (Qhat : ℕ → X × A → ℝ) (π : ℕ → X → A),
        (∀ t, 1 ≤ t → t ≤ B → IsApproxMinimax (M t).H (M t).ξ (Qhat t) (D t ω)) →
        (∀ t, Measurable (π t)) →
        (S.Along π B q₀ fun t x =>
          IsGreedyAt (M t).C (Qhat t) x (π t x) ∧ S.Retains (M t).C t x) →
        S.OccupancyBound π B q₀ (fun t => (M t).epsNoiseless (S.Qstar t)) ∧
          (S.SPstar B q₀
              - ∑ s ∈ Finset.Icc 1 B,
                  (if (M (B - s + 1)).epsNoiseless (S.Qstar (B - s + 1)) < 1 / 2 then 0
                    else S.unsolvedMass π B q₀ s)
            ≤ S.SP π B q₀) ∧
          ((∀ t, 1 ≤ t → t ≤ B → (M t).epsNoiseless (S.Qstar t) < 1 / 2) →
            S.SP π B q₀ = S.SPstar B q₀)}
      ≤ ENNReal.ofReal (∑ t ∈ Finset.Icc 1 B, (M t).δ) := by
  /-- Step 1: at each remaining horizon, pull back the noise-free uniform regression
  failure event along the sample. The target is binary because it is `Qstar`. -/
  have hbad : ∀ t, 1 ≤ t → t ≤ B →
      P (D t ⁻¹' {ω' | ¬ ∀ hhat : X × A → ℝ,
          IsApproxMinimax (M t).H (M t).ξ hhat ω' →
          ∀ z ∈ (M t).C,
            |hhat z - S.Qstar t z| ≤ (M t).epsNoiseless (S.Qstar t)})
        ≤ ENNReal.ofReal (M t).δ := by
    intro t h1 h2
    obtain ⟨hmeas, hlaw⟩ := hD t h1 h2
    refine (Measure.le_map_apply hmeas _).trans ?_
    rw [hlaw]
    exact uniform_regression_noiseless (M t) (S.Qstar t) (hM t h1 h2)
      (fun z _ => S.qstar_eq_zero_or_one t z)
  /-- Step 2: outside the union of the depth-wise failure events, every approximate
  minimax estimator has the noise-free uniform error bound. This supplies the common
  hypothesis of the occupancy bound and exact recovery. -/
  have hsub : {ω | ¬ ∀ (Qhat : ℕ → X × A → ℝ) (π : ℕ → X → A),
        (∀ t, 1 ≤ t → t ≤ B → IsApproxMinimax (M t).H (M t).ξ (Qhat t) (D t ω)) →
        (∀ t, Measurable (π t)) →
        (S.Along π B q₀ fun t x =>
          IsGreedyAt (M t).C (Qhat t) x (π t x) ∧ S.Retains (M t).C t x) →
        S.OccupancyBound π B q₀ (fun t => (M t).epsNoiseless (S.Qstar t)) ∧
          (S.SPstar B q₀
              - ∑ s ∈ Finset.Icc 1 B,
                  (if (M (B - s + 1)).epsNoiseless (S.Qstar (B - s + 1)) < 1 / 2 then 0
                    else S.unsolvedMass π B q₀ s)
            ≤ S.SP π B q₀) ∧
          ((∀ t, 1 ≤ t → t ≤ B → (M t).epsNoiseless (S.Qstar t) < 1 / 2) →
            S.SP π B q₀ = S.SPstar B q₀)}
      ⊆ ⋃ t ∈ Finset.Icc 1 B,
        D t ⁻¹' {ω' | ¬ ∀ hhat : X × A → ℝ,
          IsApproxMinimax (M t).H (M t).ξ hhat ω' →
          ∀ z ∈ (M t).C,
            |hhat z - S.Qstar t z| ≤ (M t).epsNoiseless (S.Qstar t)} := by
    intro ω hω
    by_contra hnot
    have herr : ∀ t, 1 ≤ t → t ≤ B → ∀ hhat : X × A → ℝ,
        IsApproxMinimax (M t).H (M t).ξ hhat (D t ω) →
        ∀ z ∈ (M t).C,
          |hhat z - S.Qstar t z| ≤ (M t).epsNoiseless (S.Qstar t) := by
      intro t h1 h2
      by_contra hc
      exact hnot (Set.mem_iUnion₂.2 ⟨t, Finset.mem_Icc.2 ⟨h1, h2⟩, hc⟩)
    refine hω fun Qhat π hmin hπ hal => ?_
    have hal' : S.Along π B q₀ fun t x =>
        IsGreedyAt (M t).C (Qhat t) x (π t x) ∧
          (∀ a, (x, a) ∈ (M t).C →
            |Qhat t (x, a) - S.Qstar t (x, a)| ≤
              (M t).epsNoiseless (S.Qstar t)) ∧
          S.Retains (M t).C t x := by
      unfold Along at hal ⊢
      filter_upwards [hal] with x₀ hx₀ s hs1 hsB hhit
      obtain ⟨hg, hr⟩ := hx₀ s hs1 hsB hhit
      have h1 : 1 ≤ B - s + 1 := Nat.le_add_left 1 _
      have h2 : B - s + 1 ≤ B := by omega
      exact ⟨hg, fun a ha => herr _ h1 h2 _ (hmin _ h1 h2) _ ha, hr⟩
    refine ⟨S.occupancy_bound hF hG B hV q₀ π hπ (fun t => (M t).C) Qhat
      (fun t => (M t).epsNoiseless (S.Qstar t)) hal', ?_⟩
    exact S.exact_recovery hF hG B hV q₀ π hπ (fun t => (M t).C) Qhat
      (fun t => (M t).epsNoiseless (S.Qstar t)) hal'
  /-- Step 3: take a union bound over the finitely many remaining horizons. -/
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun t ht =>
    (hM t (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2).δ_pos.le]
  exact Finset.sum_le_sum fun t ht =>
    hbad t (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2

end VerifierSystem

end LeanStatProve
