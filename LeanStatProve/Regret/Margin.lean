import LeanStatProve.Regret.Occupancy

/-!
# Fast rate under a margin condition (`thm:app-margin`)
-/

open MeasureTheory Set

namespace LeanStatProve.VerifierSystem

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (S : VerifierSystem X A)

@[blueprint "thm:app-margin"
  (statement := /-- \emph{Fast rate under a margin condition.} In the situation of the
    occupancy-sensitive bound, let $\Delta_t(x)$ be the gap between the best and second-best
    candidate action values of $Q_t^*$ over $\mathcal C_t$, let $\varepsilon_t\ge 0$, and
    assume that the conditional occupancy distributions satisfy
    \[
      O_s^{\pi}(\Delta_t\le u)\le C_\Delta u^\beta,\qquad t=B-s+1,
    \]
    for every $s=1,\dots,B$ and $u\ge 0$, with constants $C_\Delta\ge 0$, $\beta\ge 0$. Then
    \[
      \mathrm{SP}_B^{\pi}(q_0)\ \ge\ \mathrm{SP}_B^*(q_0)
      -C_\Delta\sum_{s=1}^B\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)\,
        (2\varepsilon_{B-s+1})^{\beta+1}.
    \]
    (The paper states the bound with $2C_\Delta$.) -/)]
theorem margin_bound (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (B : ℕ) (hV : MeasurableSet {x | S.Reach B x})
    (q₀ : Measure X) [IsProbabilityMeasure q₀]
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t))
    (C : ℕ → Set (X × A)) (Qhat : ℕ → X × A → ℝ) (ε : ℕ → ℝ) (hε : ∀ t, 1 ≤ t → t ≤ B → 0 ≤ ε t)
    (h : S.Along π B q₀ fun t x =>
      IsGreedyAt (C t) (Qhat t) x (π t x) ∧
        (∀ a, (x, a) ∈ C t → |Qhat t (x, a) - S.Qstar t (x, a)| ≤ ε t) ∧
        S.Retains (C t) t x)
    (CΔ β : ℝ) (hCΔ : 0 ≤ CΔ) (hβ : 0 ≤ β) (hmargin : S.MarginCondition π B q₀ C CΔ β) :
    S.MarginBound π B q₀ ε CΔ β := by
  unfold MarginBound
  /-- Notation: $t=B-s+1$, $H_s:=\{T_{\mathsf G}\ge s\}$,
  $D_s:=\{x:\Delta_t(x)\le 2\varepsilon_t\}$ and
  $E_s:=H_s\cap X_{s-1}^{-1}(D_s)$, the set of initial states whose trajectory is unsolved
  before step $s$ and has a small gap at $X_{s-1}$. The set $E_s$ need not be measurable; let
  $\widetilde E_s\supseteq E_s$ be a measurable set with $q_0(\widetilde E_s)=q_0(E_s)$. -/
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set X, ∀ s, E s = {x | (s : ℕ∞) ≤ S.hit π B x} ∩
      S.traj π B (s - 1) ⁻¹' {x | actionGap (S.Qstar (B - s + 1)) (C (B - s + 1)) x
        ≤ ENNReal.ofReal (2 * ε (B - s + 1))} := ⟨_, fun _ => rfl⟩
  have hεs : ∀ s ∈ Finset.Icc 1 B, 0 ≤ 2 * ε (B - s + 1) := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    have := hε (B - s + 1) (by omega) (by omega)
    linarith
  /-- Step 1: at a visited unsolved state $X_{s-1}$ the one-step regret is at most
  $2\varepsilon_t$, and it is $\le 0$ when $\Delta_t(X_{s-1})>2\varepsilon_t$ (no regret
  above the gap, applied to the retained optimal candidate). Hence it is at most
  $2\varepsilon_t\mathbf 1[x_0\in\widetilde E_s]$, and the telescoping lemma gives, for
  $q_0$-almost every $x_0$,
  $V_B^*(x_0)-V_B^\pi(x_0)\le\sum_{s=1}^B\mathbf 1[x_0\in\widetilde E_s]\,2\varepsilon_t$. -/
  have hae : ∀ᵐ x₀ ∂q₀, S.Vstar B x₀ - S.Vpi π B x₀ ≤
      ∑ s ∈ Finset.Icc 1 B, (toMeasurable q₀ (E s)).indicator (fun _ => (1 : ℝ)) x₀
        * (2 * ε (B - s + 1)) := by
    unfold Along at h
    filter_upwards [h] with x₀ hx₀
    have hr : ∀ s ∈ Finset.Icc 1 B, 0 ≤ (toMeasurable q₀ (E s)).indicator
        (fun _ => (1 : ℝ)) x₀ * (2 * ε (B - s + 1)) := fun s hs =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (hεs s hs)
    have hstep : ∀ s : ℕ, 1 ≤ s → s ≤ B → (s : ℕ∞) ≤ S.hit π B x₀ → ∀ a,
        S.Qstar (B - s + 1) (S.traj π B (s - 1) x₀, a)
          - S.Qstar (B - s + 1)
              (S.traj π B (s - 1) x₀, π (B - s + 1) (S.traj π B (s - 1) x₀))
          ≤ (toMeasurable q₀ (E s)).indicator (fun _ => (1 : ℝ)) x₀
              * (2 * ε (B - s + 1)) := by
      intro s h1 h2 h3 a
      obtain ⟨hg, herr, hret⟩ := hx₀ s h1 h2 h3
      by_cases hgap : actionGap (S.Qstar (B - s + 1)) (C (B - s + 1))
          (S.traj π B (s - 1) x₀) ≤ ENNReal.ofReal (2 * ε (B - s + 1))
      · have hmem : x₀ ∈ toMeasurable q₀ (E s) := by
          refine subset_toMeasurable _ _ ?_
          rw [hE]
          exact ⟨h3, hgap⟩
        rw [Set.indicator_of_mem hmem, one_mul]
        exact S.onestep_regret_le hg herr hret a
      · have hopt := hg.optimal_of_lt_gap herr
          ⟨1, by rintro _ ⟨b, rfl⟩; exact S.qstar_le_one _ _⟩ (not_le.mp hgap)
        obtain ⟨astar, hC, hmax⟩ := hret
        have h4 := hopt astar hC
        have h5 := hmax a
        have h6 := hr s (Finset.mem_Icc.mpr ⟨h1, h2⟩)
        linarith
    refine (S.regret_telescope π B (fun s => (toMeasurable q₀ (E s)).indicator
      (fun _ => (1 : ℝ)) x₀ * (2 * ε (B - s + 1))) x₀ hstep).trans
      (Finset.sum_le_sum fun s hs => ?_)
    exact mul_le_of_le_one_left (hr s hs)
      (Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one)
  /-- Step 2: integrate with respect to $q_0$:
  $\mathrm{SP}_B^*(q_0)-\mathrm{SP}_B^\pi(q_0)\le\sum_{s=1}^Bq_0(E_s)\,2\varepsilon_t$. -/
  have hint : S.SPstar B q₀ - ∑ s ∈ Finset.Icc 1 B,
      q₀.real (toMeasurable q₀ (E s)) * (2 * ε (B - s + 1)) ≤ S.SP π B q₀ :=
    S.sp_ge_of_ae_le hF hG B hV q₀ π hπ (fun s => toMeasurable q₀ (E s))
      (fun s => measurableSet_toMeasurable _ _) (fun s => 2 * ε (B - s + 1)) hae
  /-- Step 3: $q_0(E_s)\le q_0(H_s)\,O_s^\pi(D_s)
  \le\mathbb P_{q_0}^\pi(T_{\mathsf G}\ge s)\,C_\Delta(2\varepsilon_t)^\beta$. Indeed, if
  $q_0(H_s)=0$ then $q_0(E_s)=0$; otherwise
  $q_0(E_s)/q_0(H_s)=q_0(X_{s-1}^{-1}(D_s)\mid H_s)\le O_s^\pi(D_s)$ (outer measure of a
  preimage under the measurable map $X_{s-1}$), and the margin condition applies with
  $u=2\varepsilon_t\ge 0$. -/
  have hmeas : ∀ s ∈ Finset.Icc 1 B, q₀.real (toMeasurable q₀ (E s)) ≤
      S.unsolvedMass π B q₀ s * (CΔ * (2 * ε (B - s + 1)) ^ β) := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    have hu := hεs s hs
    have hHm : MeasurableSet {x | (s : ℕ∞) ≤ S.hit π B x} :=
      (S.measurableSet_le_hit hF hG π hπ B s).1
    have hT : Measurable (S.traj π B (s - 1)) := S.measurable_traj hF π hπ B (s - 1)
    have hm := hmargin s hs'.1 hs'.2 _ hu
    have hc : 0 ≤ CΔ * (2 * ε (B - s + 1)) ^ β := mul_nonneg hCΔ (Real.rpow_nonneg hu β)
    have hle : q₀ (E s) ≤ q₀ {x | (s : ℕ∞) ≤ S.hit π B x} *
        ENNReal.ofReal (CΔ * (2 * ε (B - s + 1)) ^ β) := by
      by_cases h0 : q₀ {x | (s : ℕ∞) ≤ S.hit π B x} = 0
      · have hnull : q₀ (E s) = 0 := by
          rw [hE]
          exact measure_mono_null Set.inter_subset_left h0
        rw [hnull]
        exact zero_le
      · have hcond : (q₀ {x | (s : ℕ∞) ≤ S.hit π B x})⁻¹ * q₀ (E s) ≤
            ENNReal.ofReal (CΔ * (2 * ε (B - s + 1)) ^ β) := by
          refine le_trans ?_ hm
          unfold occupancy
          refine le_trans ?_ (Measure.le_map_apply hT.aemeasurable _)
          rw [ProbabilityTheory.cond_apply hHm, hE]
        calc q₀ (E s)
            = q₀ {x | (s : ℕ∞) ≤ S.hit π B x} *
                ((q₀ {x | (s : ℕ∞) ≤ S.hit π B x})⁻¹ * q₀ (E s)) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
          _ ≤ q₀ {x | (s : ℕ∞) ≤ S.hit π B x} *
                ENNReal.ofReal (CΔ * (2 * ε (B - s + 1)) ^ β) := by
              gcongr
    calc q₀.real (toMeasurable q₀ (E s))
        = (q₀ (E s)).toReal := by rw [measureReal_def, measure_toMeasurable]
      _ ≤ (q₀ {x | (s : ℕ∞) ≤ S.hit π B x} *
            ENNReal.ofReal (CΔ * (2 * ε (B - s + 1)) ^ β)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) hle
      _ = S.unsolvedMass π B q₀ s * (CΔ * (2 * ε (B - s + 1)) ^ β) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
          rfl
  /-- Step 4: sum up, using
  $2\varepsilon_t\cdot(2\varepsilon_t)^\beta=(2\varepsilon_t)^{\beta+1}$. -/
  have hsum : ∑ s ∈ Finset.Icc 1 B, q₀.real (toMeasurable q₀ (E s)) * (2 * ε (B - s + 1))
      ≤ CΔ * ∑ s ∈ Finset.Icc 1 B,
          S.unsolvedMass π B q₀ s * (2 * ε (B - s + 1)) ^ (β + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hu := hεs s hs
    rw [Real.rpow_add_one' hu (by linarith)]
    calc q₀.real (toMeasurable q₀ (E s)) * (2 * ε (B - s + 1))
        ≤ S.unsolvedMass π B q₀ s * (CΔ * (2 * ε (B - s + 1)) ^ β)
            * (2 * ε (B - s + 1)) := mul_le_mul_of_nonneg_right (hmeas s hs) hu
      _ = CΔ * (S.unsolvedMass π B q₀ s
            * ((2 * ε (B - s + 1)) ^ β * (2 * ε (B - s + 1)))) := by ring
  linarith

omit [MeasurableSpace A] in
@[blueprint "cor:app-margin-paper"
  (statement := /-- The fast-rate bound with the constant $2C_\Delta$ of the paper:
    $\mathrm{SP}_B^{\pi}(q_0)\ge\mathrm{SP}_B^*(q_0)
      -2C_\Delta\sum_{s=1}^B\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)
      (2\varepsilon_{B-s+1})^{\beta+1}$. -/)]
theorem MarginBound.two_mul (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X) (ε : ℕ → ℝ)
    (hε : ∀ t, 1 ≤ t → t ≤ B → 0 ≤ ε t) (CΔ β : ℝ) (hCΔ : 0 ≤ CΔ)
    (h : S.MarginBound π B q₀ ε CΔ β) : S.MarginBound π B q₀ ε (2 * CΔ) β := by
  unfold MarginBound at h ⊢
  /-- The sum $\sum_s\mathbb P_{q_0}^\pi(T_{\mathsf G}\ge s)(2\varepsilon_{B-s+1})^{\beta+1}$
  is nonnegative, so replacing $C_\Delta\ge 0$ by $2C_\Delta$ weakens the bound. -/
  have hsum : 0 ≤ ∑ s ∈ Finset.Icc 1 B,
      S.unsolvedMass π B q₀ s * (2 * ε (B - s + 1)) ^ (β + 1) := by
    refine Finset.sum_nonneg fun s hs => ?_
    have hs' := Finset.mem_Icc.mp hs
    have hu : 0 ≤ 2 * ε (B - s + 1) := by
      have := hε (B - s + 1) (by omega) (by omega)
      linarith
    exact mul_nonneg measureReal_nonneg (Real.rpow_nonneg hu _)
  have hprod := mul_nonneg hCΔ hsum
  linarith

end LeanStatProve.VerifierSystem
