import LeanStatProve.Regret.Margin
import LeanStatProve.Regression.Uniform

/-!
# Main theorem: offline action-value regression implies statistical provability

`thm:main` and `cor:conditional` of the paper.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LeanStatProve.DepthModel

@[blueprint "lem:eps-nonneg"
  (statement := /-- For a valid depth model the value-estimation error is nonnegative:
    $\varepsilon\ge 0$. -/)]
theorem eps_nonneg_of_valid {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]
    (M : DepthModel Z) (Q : Z → ℝ) (hM : M.Valid Q) : 0 ≤ M.eps Q := by
  /-- Step 1: $\log(4N/\delta)\ge 0$ because $\delta<1\le N$. -/
  have hN : (1 : ℝ) ≤ M.N := by exact_mod_cast hM.N_pos
  have hlog : 0 ≤ Real.log (4 * M.N / M.δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hM.δ_pos]
    linarith [hM.δ_lt_one]
  /-- Step 2: each of the four terms (approximation error, coverage error, label noise,
  optimization tolerance) is nonnegative. -/
  have happ : 0 ≤ epsApp M.H Q M.C :=
    Real.iInf_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _
  have hcov : 0 ≤ covRadius M.c M.d M.N M.δ := by
    have h1 : 0 ≤ M.c ^ (-1 / M.d) := Real.rpow_nonneg hM.c_pos.le _
    have h2 : 0 ≤ (Real.log (4 * M.N / M.δ) / M.N) ^ (1 / M.d) :=
      Real.rpow_nonneg (div_nonneg hlog (Nat.cast_nonneg _)) _
    exact mul_nonneg (mul_nonneg (by norm_num) h1) h2
  have hnoise : 0 ≤ noiseRadius M.N M.m M.δ := Real.sqrt_nonneg _
  have hL : (0 : ℝ) ≤ (M.LH : ℝ) + M.LQ := add_nonneg M.LH.coe_nonneg M.LQ.coe_nonneg
  have hmul : 0 ≤ ((M.LH : ℝ) + M.LQ) * covRadius M.c M.d M.N M.δ := mul_nonneg hL hcov
  have hξ : 0 ≤ M.ξ := hM.ξ_nonneg
  have heps : M.eps Q = epsApp M.H Q M.C + ((M.LH : ℝ) + M.LQ) * covRadius M.c M.d M.N M.δ
      + 2 * noiseRadius M.N M.m M.δ + M.ξ := rfl
  rw [heps]
  linarith

end LeanStatProve.DepthModel

namespace LeanStatProve.VerifierSystem

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (S : VerifierSystem X A)

@[blueprint "thm:main"
  (statement := /-- \emph{Offline action-value regression implies statistical provability.}
    Fix a budget $B$ and an initial-state distribution $q_0$. For each remaining horizon
    $t=1,\dots,B$ let a depth-wise offline value-learning model on
    $\mathcal X\times\mathcal A$ be given for the target $Q_t^*$, with sample
    $D_t\sim(q_t\otimes K_t)^{\otimes N_t}$ (the samples of different horizons may be
    dependent). Then, with probability at least $1-\sum_{t=1}^B\delta_t$ over the sampled
    query pairs and rollout labels, the following holds for all ($\xi_t$-approximate) minimax
    regression estimators $\widehat Q_t\in\mathcal H_t$ and every measurable policy $\hat\pi$
    that is greedy for $\widehat Q_t$ over $\mathcal C_t$ and satisfies candidate retention on
    its relevant states:
    \[
      \mathrm{SP}_B^{\hat\pi}(q_0)\ \ge\ \mathrm{SP}_B^*(q_0)
      -2\sum_{s=1}^B\mathbb P_{q_0}^{\hat\pi}(T_{\mathsf G}\ge s)\,\varepsilon_{B-s+1},
    \]
    where $\varepsilon_t$ is the value-estimation error of the depth model. If in addition the
    conditional occupancy distributions satisfy the margin condition with constants
    $C_\Delta,\beta\ge 0$, then on the same event
    \[
      \mathrm{SP}_B^{\hat\pi}(q_0)\ \ge\ \mathrm{SP}_B^*(q_0)
      -C_\Delta\sum_{s=1}^B\mathbb P_{q_0}^{\hat\pi}(T_{\mathsf G}\ge s)\,
        (2\varepsilon_{B-s+1})^{\beta+1}.
    \] -/)]
theorem main_theorem [PseudoMetricSpace X] [PseudoMetricSpace A]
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
        S.OccupancyBound π B q₀ (fun t => (M t).eps (S.Qstar t)) ∧
          ∀ CΔ β : ℝ, 0 ≤ CΔ → 0 ≤ β →
            S.MarginCondition π B q₀ (fun t => (M t).C) CΔ β →
            S.MarginBound π B q₀ (fun t => (M t).eps (S.Qstar t)) CΔ β}
      ≤ ENNReal.ofReal (∑ t ∈ Finset.Icc 1 B, (M t).δ) := by
  /-- Step 1: for each remaining horizon $t\in\{1,\dots,B\}$, the uniform regression bound
  for the target $Q_t^*$ fails with probability at most $\delta_t$; the failure event is
  pulled back along the sample $D_t$, whose law is $(q_t\otimes K_t)^{\otimes N_t}$. -/
  have hbad : ∀ t, 1 ≤ t → t ≤ B →
      P (D t ⁻¹' {ω' | ¬ ∀ hhat : X × A → ℝ, IsApproxMinimax (M t).H (M t).ξ hhat ω' →
          ∀ z ∈ (M t).C, |hhat z - S.Qstar t z| ≤ (M t).eps (S.Qstar t)})
        ≤ ENNReal.ofReal (M t).δ := by
    intro t h1 h2
    obtain ⟨hmeas, hlaw⟩ := hD t h1 h2
    refine (Measure.le_map_apply hmeas _).trans ?_
    rw [hlaw]
    exact uniform_regression (M t) (S.Qstar t) (hM t h1 h2)
  /-- Step 2: outside the union of these $B$ failure events, the conclusion holds. Indeed,
  every approximate minimax estimator $\widehat Q_t$ then satisfies
  $\sup_{\mathcal C_t}|\widehat Q_t-Q_t^*|\le\varepsilon_t$ for all $t=1,\dots,B$; together
  with greediness and candidate retention on the relevant states (where the remaining
  horizon $t=B-s+1$ lies in $\{1,\dots,B\}$) this is the hypothesis of the
  occupancy-sensitive bound and, since $\varepsilon_t\ge 0$, of the fast-rate bound. -/
  have hsub : {ω | ¬ ∀ (Qhat : ℕ → X × A → ℝ) (π : ℕ → X → A),
        (∀ t, 1 ≤ t → t ≤ B → IsApproxMinimax (M t).H (M t).ξ (Qhat t) (D t ω)) →
        (∀ t, Measurable (π t)) →
        (S.Along π B q₀ fun t x =>
          IsGreedyAt (M t).C (Qhat t) x (π t x) ∧ S.Retains (M t).C t x) →
        S.OccupancyBound π B q₀ (fun t => (M t).eps (S.Qstar t)) ∧
          ∀ CΔ β : ℝ, 0 ≤ CΔ → 0 ≤ β →
            S.MarginCondition π B q₀ (fun t => (M t).C) CΔ β →
            S.MarginBound π B q₀ (fun t => (M t).eps (S.Qstar t)) CΔ β}
      ⊆ ⋃ t ∈ Finset.Icc 1 B,
        D t ⁻¹' {ω' | ¬ ∀ hhat : X × A → ℝ, IsApproxMinimax (M t).H (M t).ξ hhat ω' →
          ∀ z ∈ (M t).C, |hhat z - S.Qstar t z| ≤ (M t).eps (S.Qstar t)} := by
    intro ω hω
    by_contra hnot
    have herr : ∀ t, 1 ≤ t → t ≤ B → ∀ hhat : X × A → ℝ,
        IsApproxMinimax (M t).H (M t).ξ hhat (D t ω) →
        ∀ z ∈ (M t).C, |hhat z - S.Qstar t z| ≤ (M t).eps (S.Qstar t) := by
      intro t h1 h2
      by_contra hc
      exact hnot (Set.mem_iUnion₂.2 ⟨t, Finset.mem_Icc.2 ⟨h1, h2⟩, hc⟩)
    refine hω fun Qhat π hmin hπ hal => ?_
    have hal' : S.Along π B q₀ fun t x =>
        IsGreedyAt (M t).C (Qhat t) x (π t x) ∧
          (∀ a, (x, a) ∈ (M t).C →
            |Qhat t (x, a) - S.Qstar t (x, a)| ≤ (M t).eps (S.Qstar t)) ∧
          S.Retains (M t).C t x := by
      unfold Along at hal ⊢
      filter_upwards [hal] with x₀ hx₀ s hs1 hsB hhit
      obtain ⟨hg, hr⟩ := hx₀ s hs1 hsB hhit
      have h1 : 1 ≤ B - s + 1 := Nat.le_add_left 1 _
      have h2 : B - s + 1 ≤ B := by omega
      exact ⟨hg, fun a ha => herr _ h1 h2 _ (hmin _ h1 h2) _ ha, hr⟩
    refine ⟨S.occupancy_bound hF hG B hV q₀ π hπ (fun t => (M t).C) Qhat
      (fun t => (M t).eps (S.Qstar t)) hal', ?_⟩
    intro CΔ β hCΔ hβ hmargin
    exact S.margin_bound hF hG B hV q₀ π hπ (fun t => (M t).C) Qhat
      (fun t => (M t).eps (S.Qstar t))
      (fun t h1 h2 => (M t).eps_nonneg_of_valid (S.Qstar t) (hM t h1 h2))
      hal' CΔ β hCΔ hβ hmargin
  /-- Step 3: union bound over $t=1,\dots,B$; no independence between the samples of
  different horizons is needed. -/
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun t ht =>
    (hM t (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2).δ_pos.le]
  exact Finset.sum_le_sum fun t ht => hbad t (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2

@[blueprint "cor:conditional"
  (statement := /-- \emph{Interpretation on provable instances.} If
    $\sup_t\varepsilon_t\le\bar\varepsilon_B$ and the occupancy-sensitive bound holds, then
    \[
      \mathrm{SP}_B^{\hat\pi}(q_0)\ \ge\ \mathrm{SP}_B^*(q_0)
      -2\bar\varepsilon_B\,\mathrm{Len}_B^{\hat\pi}(q_0).
    \]
    If moreover $q_0(\mathrm{Prov}_B=1)>0$, then
    \[
      \mathbb E_{q_0}\bigl[V_B^{\hat\pi}(X)\mid\mathrm{Prov}_B(X)=1\bigr]
      \ \ge\ 1-\frac{2\bar\varepsilon_B\,\mathrm{Len}_B^{\hat\pi}(q_0)}{q_0(\mathrm{Prov}_B=1)}.
    \] -/)]
theorem conditional_bound (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (B : ℕ) (hV : MeasurableSet {x | S.Reach B x})
    (q₀ : Measure X) [IsProbabilityMeasure q₀]
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t))
    (ε : ℕ → ℝ) (εbar : ℝ) (hε : ∀ t, 1 ≤ t → t ≤ B → ε t ≤ εbar)
    (hocc : S.OccupancyBound π B q₀ ε) :
    (S.SPstar B q₀ - 2 * εbar * S.Len π B q₀ ≤ S.SP π B q₀) ∧
      (0 < q₀ {x | S.Reach B x} →
        1 - 2 * εbar * S.Len π B q₀ / q₀.real {x | S.Reach B x}
          ≤ ∫ x, S.Vpi π B x ∂(ProbabilityTheory.cond q₀ {x | S.Reach B x})) := by
  /-- Step 1: by the tail-sum formula
  $\mathrm{Len}_B^{\hat\pi}(q_0)=\sum_{s=1}^B\mathbb P(T_{\mathsf G}\ge s)$ and
  $\varepsilon_{B-s+1}\le\bar\varepsilon_B$, the error term of the occupancy-sensitive
  bound is at most $2\bar\varepsilon_B\,\mathrm{Len}_B^{\hat\pi}(q_0)$. -/
  have hT : ∀ s : ℕ∞, NullMeasurableSet {x | s ≤ S.hit π B x} q₀ := by
    intro s
    rcases eq_or_ne s ⊤ with rfl | hs
    · have htop : {x | (⊤ : ℕ∞) ≤ S.hit π B x} = ⋂ n : ℕ, {x | (n : ℕ∞) ≤ S.hit π B x} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, top_le_iff]
        exact ENat.eq_top_iff_forall_ge
      rw [htop]
      exact (MeasurableSet.iInter fun n =>
        (S.measurableSet_le_hit hF hG π hπ B n).1).nullMeasurableSet
    · lift s to ℕ using hs
      exact (S.measurableSet_le_hit hF hG π hπ B s).1.nullMeasurableSet
  have hlen : S.Len π B q₀ = ∑ s ∈ Finset.Icc 1 B, S.unsolvedMass π B q₀ s :=
    S.len_eq_sum π B q₀ fun s => hT s
  have hsum : ∑ s ∈ Finset.Icc 1 B, S.unsolvedMass π B q₀ s * ε (B - s + 1)
      ≤ εbar * S.Len π B q₀ := by
    rw [hlen, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hs
    have hm : 0 ≤ S.unsolvedMass π B q₀ s := by
      unfold unsolvedMass
      exact measureReal_nonneg
    have he : ε (B - s + 1) ≤ εbar := hε _ (Nat.le_add_left 1 _) (by omega)
    rw [mul_comm εbar]
    exact mul_le_mul_of_nonneg_left he hm
  have hfirst : S.SPstar B q₀ - 2 * εbar * S.Len π B q₀ ≤ S.SP π B q₀ := by
    have h : S.SPstar B q₀
        - 2 * ∑ s ∈ Finset.Icc 1 B, S.unsolvedMass π B q₀ s * ε (B - s + 1)
        ≤ S.SP π B q₀ := hocc
    linarith
  refine ⟨hfirst, fun hpos => ?_⟩
  /-- Step 2: $\mathrm{SP}_B^*(q_0)=q_0(\mathrm{Prov}_B=1)=:p>0$. -/
  have hp : 0 < q₀.real {x | S.Reach B x} :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top q₀ _)
  have hSPstar : S.SPstar B q₀ = q₀.real {x | S.Reach B x} :=
    (S.sp_eq_measure π B q₀ (S.measurableSet_le_hit hF hG π hπ B B).2 hV).2
  /-- Step 3: $0\le V_B^{\hat\pi}\le V_B^*$ and $V_B^*=0$ off $\{\mathrm{Prov}_B=1\}$, so
  $V_B^{\hat\pi}$ vanishes off the provable instances and
  $\mathrm{SP}_B^{\hat\pi}(q_0)=\int_{\{\mathrm{Prov}_B=1\}}V_B^{\hat\pi}\,\mathrm dq_0$. -/
  have hVpi0 : ∀ x, x ∉ {x | S.Reach B x} → S.Vpi π B x = 0 := by
    intro x hx
    have h1 : S.Vpi π B x ≤ S.Vstar B x := S.vpi_le_vstar π B x
    have h2 : S.Vstar B x = 0 := by
      unfold Vstar
      exact Set.indicator_of_notMem hx _
    have h3 : 0 ≤ S.Vpi π B x := by
      unfold Vpi
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    linarith
  have hSP : S.SP π B q₀ = ∫ x in {x | S.Reach B x}, S.Vpi π B x ∂q₀ := by
    unfold SP
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hVpi0).symm
  /-- Step 4: the conditional expectation given $\mathrm{Prov}_B=1$ is
  $\mathrm{SP}_B^{\hat\pi}(q_0)/p$, and dividing the first bound by $p$ gives the claim. -/
  have hcond : ∫ x, S.Vpi π B x ∂(ProbabilityTheory.cond q₀ {x | S.Reach B x})
      = (q₀.real {x | S.Reach B x})⁻¹ * S.SP π B q₀ := by
    rw [hSP]
    unfold ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  rw [hcond, inv_mul_eq_div, le_div_iff₀ hp, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  rw [hSPstar] at hfirst
  exact hfirst

end LeanStatProve.VerifierSystem
