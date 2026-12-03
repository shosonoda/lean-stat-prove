import LeanStatProve.Regression.Coverage
import LeanStatProve.ToMathlib.HoeffdingAverage

/-!
# Uniform regression error on the concentration set (`thm:app-regression`)
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace LeanStatProve

variable {Z : Type*}

/-! ## Measure-theoretic helpers -/

@[blueprint "lem:compprod-fst-null"
  (statement := /-- Let $q$ be an s-finite measure and $K$ a Markov kernel. If $q(T)=0$ (for a
    possibly non-measurable set $T$) then $(q\otimes K)(T\times\mathcal Y)=0$: the first
    marginal of $q\otimes K$ is $q$. -/)]
theorem compProd_fst_preimage_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (q : Measure X) [SFinite q] (K : Kernel X Y) [IsMarkovKernel K] {T : Set X}
    (hT : q T = 0) : (q ⊗ₘ K) (Prod.fst ⁻¹' T) = 0 := by
  /-- Enlarge $T$ to a measurable null set $T'$; then
  $(q\otimes K)(T'\times\mathcal Y)=q(T')=0$ because the first marginal of $q\otimes K$ is
  $q$. -/
  obtain ⟨T', hTT', hT'm, hT'0⟩ := exists_measurable_superset_of_null hT
  refine measure_mono_null (preimage_mono hTT') ?_
  rw [← Measure.fst_apply hT'm, Measure.fst_compProd]
  exact hT'0

@[blueprint "lem:pi-exists-mem-le"
  (statement := /-- \emph{Union bound for i.i.d.\ samples.} Let $\nu$ be a probability measure
    and $S$ a (possibly non-measurable) set. Under the product measure $\nu^{\otimes n}$,
    \[
      \nu^{\otimes n}\bigl(\exists i,\ \omega_i\in S\bigr)\le n\,\nu(S).
    \] -/)]
theorem pi_exists_mem_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (S : Set Ω) :
    (Measure.pi fun _ : ι => ν) {ω | ∃ i, ω i ∈ S} ≤ Fintype.card ι * ν S := by
  /-- The event is the union over $i$ of the preimages of $S$ under the coordinate
  projections, each of which has outer measure at most $\nu(S)$ since the $i$-th marginal of
  the product is $\nu$. -/
  have h : {ω : ι → Ω | ∃ i, ω i ∈ S} = ⋃ i, Function.eval i ⁻¹' S := by
    ext ω
    simp
  rw [h]
  calc (Measure.pi fun _ : ι => ν) (⋃ i, Function.eval i ⁻¹' S)
      ≤ ∑ i, (Measure.pi fun _ : ι => ν) (Function.eval i ⁻¹' S) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ν S := Finset.sum_le_sum fun i _ => by
        have hmp := measurePreserving_eval (fun _ : ι => ν) i
        calc (Measure.pi fun _ : ι => ν) (Function.eval i ⁻¹' S)
            ≤ ((Measure.pi fun _ : ι => ν).map (Function.eval i)) S :=
              Measure.le_map_apply hmp.measurable.aemeasurable S
          _ = ν S := by rw [hmp.map_eq]
    _ = Fintype.card ι * ν S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## The deterministic part -/

@[blueprint "lem:reg-det"
  (statement := /-- \emph{Deterministic part of the regression analysis.} Suppose $Q$ is
    $L_Q$-Lipschitz and every $h\in\mathcal H$ is $L_H$-Lipschitz on $\mathcal C$, all with
    values in $[0,1]$ on $\mathcal C$. Let a sample satisfy: the query points lie in
    $\mathcal C$ and form an $\eta$-net of $\mathcal C$, and
    $\max_i|\bar Y_i-Q(Z_i)|\le\alpha$. Then every $\xi$-approximate minimax estimator
    $\hat h$ satisfies
    \[
      \|\hat h-Q\|_{L_\infty(\mathcal C)}\le
      \varepsilon_{\mathrm{app}}+(L_H+L_Q)\eta+2\alpha+\xi .
    \] -/)]
theorem regression_deterministic [PseudoMetricSpace Z] {N m : ℕ} (C : Set Z)
    (H : Set (Z → ℝ)) (Q : Z → ℝ) (LQ LH : ℝ≥0) (η α ξ : ℝ)
    (hQ : LipschitzOnWith LQ Q C) (hQ01 : ∀ z ∈ C, Q z ∈ Icc (0 : ℝ) 1)
    (hH : ∀ h ∈ H, LipschitzOnWith LH h C) (hH01 : ∀ h ∈ H, ∀ z ∈ C, h z ∈ Icc (0 : ℝ) 1)
    (ω : Sample Z N m) (hmem : ∀ i, (ω i).1 ∈ C)
    (hnet : ∀ z ∈ C, ∃ i, dist z (ω i).1 < η)
    (hlabel : ∀ i, |labelMean (ω i).2 - Q (ω i).1| ≤ α)
    (hhat : Z → ℝ) (hmin : IsApproxMinimax H ξ hhat ω) :
    ∀ z ∈ C, |hhat z - Q z| ≤ epsApp H Q C + (LH + LQ) * η + 2 * α + ξ := by
  intro z hz
  obtain ⟨hhatH, hmin'⟩ := hmin
  /-- Step 0: fix $z\in\mathcal C$ and a sample point $Z_{i_0}$ with $d(z,Z_{i_0})<\eta$ (so
  the sample is nonempty and $\eta>0$). All suprema below are over bounded families: the
  functions take values in $[0,1]$ on $\mathcal C$, and the sample is finite. -/
  obtain ⟨i₀, hi₀⟩ := hnet z hz
  have hη : 0 ≤ η := dist_nonneg.trans hi₀.le
  have : Nonempty C := ⟨⟨z, hz⟩⟩
  have : Nonempty H := ⟨⟨hhat, hhatH⟩⟩
  have : Nonempty (Fin N) := ⟨i₀⟩
  have hbdd : ∀ h ∈ H, BddAbove (range fun w : C => |h w - Q w|) := by
    intro h hh
    refine ⟨1, ?_⟩
    rintro _ ⟨w, rfl⟩
    have h1 := hH01 h hh w w.2
    have h2 := hQ01 w w.2
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hfin : ∀ (h : Z → ℝ) (i : Fin N), |h (ω i).1 - labelMean (ω i).2| ≤ maxDev h ω :=
    fun h i => le_ciSup (f := fun i : Fin N => |h (ω i).1 - labelMean (ω i).2|)
      (Finite.bddAbove_range _) i
  /-- Step 1: it suffices to prove the bound with an extra $\xi'>0$. Choose $h'\in\mathcal H$
  with $\|h'-Q\|_{L_\infty(\mathcal C)}<\varepsilon_{\mathrm{app}}+\xi'$. -/
  refine le_of_forall_pos_le_add fun ξ' hξ' => ?_
  have hlt : (⨅ h : H, ⨆ w : C, |(h : Z → ℝ) w - Q w|) < epsApp H Q C + ξ' :=
    lt_add_of_pos_right (epsApp H Q C) hξ'
  obtain ⟨h', hh'⟩ := exists_lt_of_ciInf_lt hlt
  have hh'C : ∀ w ∈ C, |(h' : Z → ℝ) w - Q w| ≤ epsApp H Q C + ξ' := fun w hw =>
    (le_ciSup (hbdd h' h'.2) ⟨w, hw⟩).trans hh'.le
  /-- Step 2: on the sample, $|h'(Z_i)-\bar Y_i|\le|h'(Z_i)-Q(Z_i)|+|Q(Z_i)-\bar Y_i|\le
  \varepsilon_{\mathrm{app}}+\xi'+\alpha$, so the empirical minimax loss of $h'$ is at most
  $\varepsilon_{\mathrm{app}}+\xi'+\alpha$. -/
  have hdev' : maxDev (h' : Z → ℝ) ω ≤ epsApp H Q C + ξ' + α := by
    unfold maxDev
    refine ciSup_le fun i => ?_
    have h1 := abs_le.1 (hh'C _ (hmem i))
    have h2 := abs_le.1 (hlabel i)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  /-- Step 3: by approximate minimaxity,
  $\max_i|\hat h(Z_i)-\bar Y_i|\le\varepsilon_{\mathrm{app}}+\xi'+\alpha+\xi$, hence
  $|\hat h(Z_i)-Q(Z_i)|\le\varepsilon_{\mathrm{app}}+\xi'+2\alpha+\xi$ at every sample
  point. -/
  have hdev : ∀ i, |hhat (ω i).1 - Q (ω i).1| ≤ epsApp H Q C + ξ' + 2 * α + ξ := by
    intro i
    have h0 : |hhat (ω i).1 - labelMean (ω i).2| ≤ epsApp H Q C + ξ' + α + ξ := by
      have := hfin hhat i
      have := hmin' h' h'.2
      linarith
    have h1 := abs_le.1 h0
    have h2 := abs_le.1 (hlabel i)
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  /-- Step 4: transfer from the sample point $Z_{i_0}$ to $z$ by the Lipschitz conditions:
  $|\hat h(z)-Q(z)|\le|\hat h(z)-\hat h(Z_{i_0})|+|\hat h(Z_{i_0})-Q(Z_{i_0})|
  +|Q(Z_{i_0})-Q(z)|\le(L_H+L_Q)\eta+\varepsilon_{\mathrm{app}}+\xi'+2\alpha+\xi$. Finally let
  $\xi'\to0$. -/
  have hL1 := (hH hhat hhatH).dist_le_mul z hz (ω i₀).1 (hmem i₀)
  have hL2 := hQ.dist_le_mul z hz (ω i₀).1 (hmem i₀)
  rw [Real.dist_eq] at hL1 hL2
  have e1 : (LH : ℝ) * dist z (ω i₀).1 ≤ LH * η :=
    mul_le_mul_of_nonneg_left hi₀.le LH.coe_nonneg
  have e2 : (LQ : ℝ) * dist z (ω i₀).1 ≤ LQ * η :=
    mul_le_mul_of_nonneg_left hi₀.le LQ.coe_nonneg
  have e3 : ((LH : ℝ) + LQ) * η = LH * η + LQ * η := by ring
  have hd := abs_le.1 (hdev i₀)
  have hL1' := abs_le.1 hL1
  have hL2' := abs_le.1 hL2
  rw [e3]
  exact abs_le.2 ⟨by linarith [hd.1, hL1'.1, hL2'.2], by linarith [hd.2, hL1'.2, hL2'.1]⟩

/-! ## Concentration of the averaged labels -/

@[blueprint "lem:label-concentration"
  (statement := /-- \emph{Concentration of the averaged rollout labels} (Hoeffding). Let $K$
    be a rollout-label kernel for $Q$ on $\mathcal C$ with $m$ labels, let $Q$ be
    Lipschitz on $\mathcal C$ and $q(\mathcal C^c)=0$. Then for every $\alpha>0$,
    \[
      (q\otimes K)\bigl(|\bar Y-Q(Z)|>\alpha\bigr)\le 2e^{-2m\alpha^2}.
    \] -/)]
theorem label_concentration [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {m : ℕ} (q : Measure Z) [IsProbabilityMeasure q] (C : Set Z)
    (hsupp : q Cᶜ = 0) (K : Kernel Z (Fin m → ℝ)) (Q : Z → ℝ) (LQ : ℝ≥0)
    (hQ : LipschitzOnWith LQ Q C) (hK : IsLabelKernel K Q C) {α : ℝ} (hα : 0 < α) :
    (q ⊗ₘ K) {p | α < |labelMean p.2 - Q p.1|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * m * α ^ 2)) := by
  have := hK.markov
  /-- Step 1: $Q$ is only defined (Lipschitz) on $\mathcal C$, which need not be measurable.
  Extend $Q|_{\mathcal C}$ to a globally Lipschitz, hence measurable, function $\tilde Q$.
  The event $\{|\bar Y-Q(Z)|>\alpha\}$ is contained in
  $\{|\bar Y-\tilde Q(Z)|>\alpha\}\cup\{Z\notin\mathcal C\}$, the first set is measurable
  and the second is $(q\otimes K)$-null. -/
  obtain ⟨Qt, hQt, hEq⟩ := hQ.extend_real
  have hQtm : Measurable Qt := hQt.continuous.measurable
  have hlm : Measurable (fun y : Fin m → ℝ => labelMean y) := by
    unfold labelMean
    fun_prop
  have hSm : MeasurableSet {p : Z × (Fin m → ℝ) | α < |labelMean p.2 - Qt p.1|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        ((hlm.comp measurable_snd).sub (hQtm.comp measurable_fst)))
  have hsub : {p : Z × (Fin m → ℝ) | α < |labelMean p.2 - Q p.1|}
      ⊆ {p | α < |labelMean p.2 - Qt p.1|} ∪ Prod.fst ⁻¹' Cᶜ := by
    intro p hp
    by_cases hpC : p.1 ∈ C
    · left
      have hp' : α < |labelMean p.2 - Q p.1| := hp
      rw [hEq hpC] at hp'
      exact hp'
    · right
      exact hpC
  /-- Step 2: for every $z\in\mathcal C$, under $K(z)$ the labels are independent,
  $[0,1]$-valued with mean $Q(z)=\tilde Q(z)$, so Hoeffding's inequality gives
  $K(z)(|\bar Y-\tilde Q(z)|>\alpha)\le 2e^{-2m\alpha^2}$. -/
  have hae : ∀ᵐ z ∂q,
      K z (Prod.mk z ⁻¹' {p : Z × (Fin m → ℝ) | α < |labelMean p.2 - Qt p.1|})
        ≤ ENNReal.ofReal (2 * Real.exp (-2 * m * α ^ 2)) := by
    filter_upwards [mem_ae_iff.2 hsupp] with z hz
    have h := measure_abs_avg_sub_gt_le (μ := K z) (hK.indep z hz)
      (fun j => (measurable_pi_apply j).aemeasurable) (hK.range z hz)
      (c := Qt z) (fun j => (hK.mean z hz j).trans (hEq hz)) hα
    rw [Fintype.card_fin] at h
    exact h
  /-- Step 3: integrate over $z\sim q$ (which is carried by $\mathcal C$):
  $(q\otimes K)(|\bar Y-\tilde Q(Z)|>\alpha)=\int K(z)(\cdot)\,q(dz)\le 2e^{-2m\alpha^2}$. -/
  have hS : (q ⊗ₘ K) {p : Z × (Fin m → ℝ) | α < |labelMean p.2 - Qt p.1|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * m * α ^ 2)) := by
    rw [Measure.compProd_apply hSm]
    calc ∫⁻ z, K z (Prod.mk z ⁻¹' {p : Z × (Fin m → ℝ) | α < |labelMean p.2 - Qt p.1|}) ∂q
        ≤ ∫⁻ _z, ENNReal.ofReal (2 * Real.exp (-2 * m * α ^ 2)) ∂q := lintegral_mono_ae hae
      _ = ENNReal.ofReal (2 * Real.exp (-2 * m * α ^ 2)) := by
          rw [lintegral_const, measure_univ, mul_one]
  calc (q ⊗ₘ K) {p | α < |labelMean p.2 - Q p.1|}
      ≤ (q ⊗ₘ K) ({p | α < |labelMean p.2 - Qt p.1|} ∪ Prod.fst ⁻¹' Cᶜ) := measure_mono hsub
    _ ≤ (q ⊗ₘ K) {p | α < |labelMean p.2 - Qt p.1|} + (q ⊗ₘ K) (Prod.fst ⁻¹' Cᶜ) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * m * α ^ 2)) := by
        rw [compProd_fst_preimage_null q K hsupp, add_zero]
        exact hS

/-! ## The uniform regression bound -/

@[blueprint "thm:app-regression"
  (statement := /-- \emph{Uniform regression error.} Under the depth-wise conditions of the
    offline value-learning model (for a target $Q$), with probability at least $1-\delta$
    over the sample, every $\xi$-approximate minimax regression estimator
    $\widehat Q\in\mathcal H$ satisfies
    \[
      \|\widehat Q-Q\|_{L_\infty(\mathcal C)}\le
      \varepsilon_{\mathrm{app}}
      +C_{\mathrm{cov}}(L_H+L_Q)c^{-1/d}\Bigl(\frac{\log(4N/\delta)}{N}\Bigr)^{1/d}
      +2\sqrt{\frac{\log(4N/\delta)}{2m}}+\xi .
    \] -/)]
theorem uniform_regression [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (M : DepthModel Z) (Q : Z → ℝ) (hM : M.Valid Q) :
    M.law {ω | ¬ ∀ hhat : Z → ℝ, IsApproxMinimax M.H M.ξ hhat ω →
        ∀ z ∈ M.C, |hhat z - Q z| ≤ M.eps Q}
      ≤ ENNReal.ofReal M.δ := by
  have := hM.prob
  have := hM.label.markov
  have hlaw : M.law = Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K := rfl
  rw [hlaw]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = covRadius M.c M.d M.N M.δ := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = noiseRadius M.N M.m M.δ := ⟨_, rfl⟩
  have heps : M.eps Q = epsApp M.H Q M.C + (M.LH + M.LQ) * η + 2 * α + M.ξ := by
    rw [hη, hα]
    rfl
  have hNpos : (0 : ℝ) < M.N := Nat.cast_pos.2 hM.N_pos
  have hmpos : (0 : ℝ) < M.m := Nat.cast_pos.2 hM.m_pos
  have hδpos : (0 : ℝ) < M.δ := hM.δ_pos
  have hxpos : (0 : ℝ) < 4 * M.N / M.δ := div_pos (by linarith) hδpos
  have hlogpos : 0 < Real.log (4 * M.N / M.δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδpos]
    have h1 : (1 : ℝ) ≤ M.N := Nat.one_le_cast.2 hM.N_pos
    linarith [hM.δ_lt_one]
  have hαpos : 0 < α := by
    rw [hα]
    exact Real.sqrt_pos.2 (div_pos hlogpos (by linarith))
  /-- Step 1 (good event). Let $\eta$ be the covering radius and
  $\alpha=\sqrt{\log(4N/\delta)/(2m)}$. If all query points lie in $\mathcal C$, they form
  an $\eta$-net of $\mathcal C$, and $\max_i|\bar Y_i-Q(Z_i)|\le\alpha$, then the
  deterministic lemma gives the claimed bound for every approximate minimax estimator. Hence
  the bad event is contained in the union of the three complementary events. -/
  have hsub : {ω : Sample Z M.N M.m | ¬ ∀ hhat : Z → ℝ, IsApproxMinimax M.H M.ξ hhat ω →
        ∀ z ∈ M.C, |hhat z - Q z| ≤ M.eps Q}
      ⊆ {ω | ∃ i, ω i ∈ Prod.fst ⁻¹' M.Cᶜ}
        ∪ {ω | ¬ ∀ z ∈ M.C, ∃ i, dist z (ω i).1 < η}
        ∪ {ω | ∃ i, ω i ∈ {p : Z × (Fin M.m → ℝ) | α < |labelMean p.2 - Q p.1|}} := by
    intro ω hω
    by_contra hnot
    have h1 : ∀ i, (ω i).1 ∈ M.C := fun i => by
      by_contra hi
      exact hnot (Or.inl (Or.inl ⟨i, hi⟩))
    have h2 : ∀ z ∈ M.C, ∃ i, dist z (ω i).1 < η := by
      by_contra h
      exact hnot (Or.inl (Or.inr h))
    have h3 : ∀ i, |labelMean (ω i).2 - Q (ω i).1| ≤ α := fun i => by
      by_contra hi
      exact hnot (Or.inr ⟨i, not_le.1 hi⟩)
    refine hω fun hhat hmin => ?_
    rw [heps]
    exact regression_deterministic M.C M.H Q M.LQ M.LH η α M.ξ hM.lipQ hM.rangeQ hM.lipH
      hM.rangeH ω h1 h2 h3 hhat hmin
  /-- Step 2: the event that some query point falls outside $\mathcal C$ is null, because
  $q(\mathcal C^c)=0$ and the first marginal of $q\otimes K$ is $q$. -/
  have hB1 : (Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
      {ω | ∃ i, ω i ∈ Prod.fst ⁻¹' M.Cᶜ} ≤ 0 := by
    have h := pi_exists_mem_le (ι := Fin M.N) (M.q ⊗ₘ M.K) (Prod.fst ⁻¹' M.Cᶜ)
    rw [compProd_fst_preimage_null M.q M.K hM.supp, mul_zero] at h
    exact h
  /-- Step 3: the query points $(Z_i)_i$ are i.i.d.\ from $q$ (the image of the sample law
  under the coordinatewise first projection is $q^{\otimes N}$), so by the coverage lemma
  with confidence $\delta/2$ they fail to be an $\eta$-net with probability at most
  $\delta/2$. -/
  have hB2 : (Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
      {ω | ¬ ∀ z ∈ M.C, ∃ i, dist z (ω i).1 < η} ≤ ENNReal.ofReal (M.δ / 2) := by
    have hfst : (M.q ⊗ₘ M.K).map Prod.fst = M.q := Measure.fst_compProd M.q M.K
    have hmap := Measure.pi_map_pi (μ := fun _ : Fin M.N => M.q ⊗ₘ M.K)
      (f := fun _ => (Prod.fst : Z × (Fin M.m → ℝ) → Z))
      (hμ := fun _ => by rw [hfst]; infer_instance) (fun _ => measurable_fst.aemeasurable)
    simp only [hfst] at hmap
    have h2δ : 2 * (M.δ / 2) = M.δ := by ring
    have hcov := coverage M.q M.C (δ := M.δ / 2) hM.c_pos hM.d_pos hM.N_pos
      (half_pos hδpos) (by linarith [hM.δ_lt_one]) hM.mass
      (by rw [h2δ]; exact hM.radius_le)
    rw [h2δ, ← hη] at hcov
    have hf : Measurable fun (ω : Sample Z M.N M.m) (i : Fin M.N) => (ω i).1 :=
      Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
    have hle := Measure.le_map_apply (μ := Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
      hf.aemeasurable {ω' : Fin M.N → Z | ¬ ∀ z ∈ M.C, ∃ i, dist z (ω' i) < η}
    rw [hmap] at hle
    exact hle.trans hcov
  /-- Step 4: by the label concentration lemma and a union bound over the $N$ query points,
  $\max_i|\bar Y_i-Q(Z_i)|>\alpha$ has probability at most
  $N\cdot 2e^{-2m\alpha^2}=N\cdot\delta/(2N)=\delta/2$. -/
  have hexp : 2 * Real.exp (-2 * M.m * α ^ 2) = M.δ / (2 * M.N) := by
    have hsq : α ^ 2 = Real.log (4 * M.N / M.δ) / (2 * M.m) := by
      rw [hα]
      exact Real.sq_sqrt (div_nonneg hlogpos.le (by linarith))
    have hneg : -2 * (M.m : ℝ) * α ^ 2 = -Real.log (4 * M.N / M.δ) := by
      rw [hsq]
      field_simp
    rw [hneg, Real.exp_neg, Real.exp_log hxpos, inv_div]
    field_simp
    ring
  have hB3 : (Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
      {ω | ∃ i, ω i ∈ {p : Z × (Fin M.m → ℝ) | α < |labelMean p.2 - Q p.1|}}
        ≤ ENNReal.ofReal (M.δ / 2) := by
    have hlc := label_concentration M.q M.C hM.supp M.K Q M.LQ hM.lipQ hM.label hαpos
    rw [hexp] at hlc
    calc (Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
          {ω | ∃ i, ω i ∈ {p : Z × (Fin M.m → ℝ) | α < |labelMean p.2 - Q p.1|}}
        ≤ Fintype.card (Fin M.N)
            * (M.q ⊗ₘ M.K) {p : Z × (Fin M.m → ℝ) | α < |labelMean p.2 - Q p.1|} :=
          pi_exists_mem_le _ _
      _ ≤ (M.N : ℝ≥0∞) * ENNReal.ofReal (M.δ / (2 * M.N)) := by
          rw [Fintype.card_fin]
          gcongr
      _ = ENNReal.ofReal (M.δ / 2) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          field_simp
  /-- Step 5: add the three bounds: $0+\delta/2+\delta/2=\delta$. -/
  calc (Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
        {ω | ¬ ∀ hhat : Z → ℝ, IsApproxMinimax M.H M.ξ hhat ω →
          ∀ z ∈ M.C, |hhat z - Q z| ≤ M.eps Q}
      ≤ (Measure.pi fun _ : Fin M.N => M.q ⊗ₘ M.K)
          ({ω | ∃ i, ω i ∈ Prod.fst ⁻¹' M.Cᶜ}
            ∪ {ω | ¬ ∀ z ∈ M.C, ∃ i, dist z (ω i).1 < η}
            ∪ {ω | ∃ i, ω i ∈ {p : Z × (Fin M.m → ℝ) | α < |labelMean p.2 - Q p.1|}}) :=
        measure_mono hsub
    _ ≤ 0 + ENNReal.ofReal (M.δ / 2) + ENNReal.ofReal (M.δ / 2) :=
        (measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add hB1 hB2)) hB3)
    _ = ENNReal.ofReal M.δ := by
        rw [zero_add, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

end LeanStatProve
