import LeanStatProve.Main
import LeanStatProve.Regret.General
import LeanStatProve.MDP.DetMDP

/-!
# Learning from rollouts of an arbitrary behaviour policy (beyond the paper)

The paper assumes oracle labels with conditional mean `Q_t^*`. Real rollout labels are
produced by some behaviour policy `μ`: after the action `a` at `x`, one rolls out `μ` for
the remaining budget and records success, which has conditional mean exactly
`Q_t^μ(x,a) = V_{t-1}^μ(F(x,a))`. Greedy proving with scores regressed on such labels is one
step of approximate policy improvement: the learned prover is at least as good as `μ`, up to
the occupancy-weighted value-estimation error.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LeanStatProve.VerifierSystem

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (S : VerifierSystem X A)

@[blueprint "lem:vrand-range"
  (statement := /-- $0\le V_t^\mu(x)\le 1$ for every family of Markov kernels $\mu$. -/)]
theorem vrand_mem_Icc (μ : ℕ → Kernel X A) [∀ t, IsMarkovKernel (μ t)] (t : ℕ) (x : X) :
    S.Vrand μ t x ∈ Icc (0 : ℝ) 1 := by
  /-- Membership in the closed interval is a pair of bounds. -/
  rw [mem_Icc]
  induction t generalizing x with
  | zero =>
      /-- At horizon zero the value is the solved-set indicator. -/
      by_cases hx : x ∈ S.solved <;>
        simp [VerifierSystem.Vrand, Set.indicator, hx]
  | succ t ih =>
      /-- The integral is at most one, including when the integrand is not integrable. -/
      have hint : (∫ a, S.Vrand μ t (S.step x a) ∂(μ (t + 1) x)) ≤ 1 := by
        by_cases hi : Integrable (fun a => S.Vrand μ t (S.step x a))
            (μ (t + 1) x)
        · calc
            (∫ a, S.Vrand μ t (S.step x a) ∂(μ (t + 1) x))
                ≤ ∫ _, (1 : ℝ) ∂(μ (t + 1) x) :=
              integral_mono hi (integrable_const _) (fun a => (ih (S.step x a)).2)
            _ = 1 := by simp
        · rw [integral_undef hi]
          exact zero_le_one
      /-- The solved-set indicator also takes values between zero and one. -/
      have hind : 0 ≤ S.solved.indicator (fun _ => (1 : ℝ)) x ∧
          S.solved.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
        by_cases hx : x ∈ S.solved <;> simp [Set.indicator, hx]
      /-- The maximum of the indicator and the integral therefore lies in the interval. -/
      simp only [VerifierSystem.Vrand]
      exact ⟨hind.1.trans (le_max_left _ _), max_le hind.2 hint⟩

@[blueprint "lem:meas-vrand"
  (statement := /-- If $F$ and $\mathsf G$ are measurable, $V_t^\mu$ is measurable for every
    family of Markov kernels $\mu$. -/)]
theorem measurable_vrand (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (μ : ℕ → Kernel X A) [∀ t, IsMarkovKernel (μ t)] (t : ℕ) :
    Measurable (S.Vrand μ t) := by
  induction t with
  | zero =>
      /-- At horizon zero, the value is the indicator of the measurable solved set. -/
      simpa only [VerifierSystem.Vrand] using
        (measurable_const.indicator hG :
          Measurable (S.solved.indicator fun _ : X => (1 : ℝ)))
  | succ t ih =>
      /-- The integrand is jointly measurable by the induction hypothesis and `hF`. -/
      have hjoint : Measurable (fun z : X × A => S.Vrand μ t (S.step z.1 z.2)) :=
        ih.comp hF
      /-- Integration against the Markov kernel preserves measurability. -/
      have hint : Measurable (fun x : X =>
          ∫ a, S.Vrand μ t (S.step x a) ∂(μ (t + 1) x)) :=
        (hjoint.stronglyMeasurable.integral_kernel_prod_right'
          (κ := μ (t + 1))).measurable
      /-- Taking the maximum with the solved-set indicator preserves measurability. -/
      have hind : Measurable (S.solved.indicator fun _ : X => (1 : ℝ)) :=
        measurable_const.indicator hG
      simpa only [VerifierSystem.Vrand] using hind.max hint

@[blueprint "lem:improvable-vrand"
  (statement := /-- \emph{The value of a rollout policy is improvable.} Let $F$ and
    $\mathsf G$ be measurable, $t\ge 1$ and $x\notin\mathsf G$. If $\mu_t(\cdot\mid x)$ is
    concentrated on the candidate actions $\{a:(x,a)\in\mathcal C\}$, then some candidate
    action $a$ satisfies $V_t^\mu(x)\le V_{t-1}^\mu(F(x,a))$. -/)]
theorem improvableAt_vrand (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (μ : ℕ → Kernel X A) [∀ t, IsMarkovKernel (μ t)]
    (C : Set (X × A)) (t : ℕ) (ht : 1 ≤ t) (x : X) (hx : x ∉ S.solved)
    (hsupp : μ t x (slice C x)ᶜ = 0) :
    S.ImprovableAt (S.Vrand μ) C 0 t x := by
  /-- Write the positive remaining horizon as a successor. -/
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  /-- The one-step value integrand is measurable and bounded, hence integrable. -/
  have hstep : Measurable (fun a => S.step x a) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hf_meas : Measurable (fun a => S.Vrand μ t' (S.step x a)) :=
    (measurable_vrand S hF hG μ t').comp hstep
  have hf_int : Integrable (fun a => S.Vrand μ t' (S.step x a)) (μ (t' + 1) x) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hf_meas.aestronglyMeasurable ?_
    filter_upwards with a
    have ha := S.vrand_mem_Icc μ t' (S.step x a)
    rw [Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact ha.2
  /-- Since `x` is unsolved, the value recursion reduces to the nonnegative integral. -/
  have hInt_nonneg :
      0 ≤ ∫ a, S.Vrand μ t' (S.step x a) ∂(μ (t' + 1) x) :=
    integral_nonneg fun a => (S.vrand_mem_Icc μ t' (S.step x a)).1
  have hV : S.Vrand μ (t' + 1) x =
      ∫ a, S.Vrand μ t' (S.step x a) ∂(μ (t' + 1) x) := by
    simp [VerifierSystem.Vrand, Set.indicator, hx, max_eq_right hInt_nonneg]
  /-- Outside the null complement of the candidate slice, some action dominates the integral. -/
  obtain ⟨a, ha, hle⟩ := exists_notMem_null_integral_le hf_int hsupp
  have haC : (x, a) ∈ C := by
    simpa [slice] using ha
  refine ⟨a, haC, ?_⟩
  rw [hV]
  simpa using hle

@[blueprint "thm:rollout-occupancy"
  (statement := /-- \emph{Approximate policy improvement.} Let $\mu$ be a randomized Markov
    rollout policy and $\pi$ a measurable deterministic policy. Assume that on the relevant
    states of $\pi$: $\pi_t(x)$ is greedy for $\widehat Q_t$ over $\mathcal C_t$,
    $\sup_{a:(x,a)\in\mathcal C_t}|\widehat Q_t(x,a)-Q_t^\mu(x,a)|\le\varepsilon_t$, and
    $\mu_t(\cdot\mid x)$ is concentrated on the candidate actions. Then
    \[
      \mathrm{SP}_B^{\pi}(q_0)\ \ge\ \mathrm{SP}_B^{\mu}(q_0)
      -2\sum_{s=1}^B\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)\,\varepsilon_{B-s+1}.
    \] -/)]
theorem policy_improvement_bound (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (B : ℕ) (q₀ : Measure X) [IsProbabilityMeasure q₀]
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t))
    (μ : ℕ → Kernel X A) [∀ t, IsMarkovKernel (μ t)]
    (C : ℕ → Set (X × A)) (Qhat : ℕ → X × A → ℝ) (ε : ℕ → ℝ)
    (h : S.Along π B q₀ fun t x =>
      IsGreedyAt (C t) (Qhat t) x (π t x) ∧
        (∀ a, (x, a) ∈ C t → |Qhat t (x, a) - S.Qrand μ t (x, a)| ≤ ε t) ∧
        μ t x (slice (C t) x)ᶜ = 0) :
    S.SPrand μ B q₀ - 2 * ∑ s ∈ Finset.Icc 1 B, S.unsolvedMass π B q₀ s * ε (B - s + 1)
      ≤ S.SP π B q₀ := by
  /-- The rollout value is measurable, bounded, and vanishes at unsolved horizon-zero states. -/
  have hWint : Integrable (S.Vrand μ B) q₀ := by
    refine Integrable.of_bound (S.measurable_vrand hF hG μ B).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (S.vrand_mem_Icc μ B x).1]
    exact (S.vrand_mem_Icc μ B x).2
  have hW1 : ∀ t x, x ∈ S.solved → S.Vrand μ t x ≤ 1 :=
    fun t x _ => (S.vrand_mem_Icc μ t x).2
  have hW0 : ∀ x, x ∉ S.solved → S.Vrand μ 0 x ≤ 0 := by
    intro x hx
    simp [VerifierSystem.Vrand, Set.indicator, hx]
  /-- Strengthen the along-trajectory hypothesis with rollout improvability. -/
  have halong : S.Along π B q₀ fun t x =>
      IsGreedyAt (C t) (Qhat t) x (π t x) ∧
        (∀ a, (x, a) ∈ C t →
          |Qhat t (x, a) - S.lookahead (S.Vrand μ) t (x, a)| ≤ ε t) ∧
        S.ImprovableAt (S.Vrand μ) (C t) 0 t x := by
    unfold VerifierSystem.Along at h ⊢
    filter_upwards [h] with x₀ hx₀
    intro s hs hBs hhit
    have hx := hx₀ s hs hBs hhit
    have huns : S.traj π B (s - 1) x₀ ∉ S.solved := by
      have hhit' := hhit
      rw [S.le_hit_iff] at hhit'
      exact hhit' (s - 1) (by omega)
    refine ⟨hx.1, ?_, ?_⟩
    · simpa only [VerifierSystem.Qrand] using hx.2.1
    · exact S.improvableAt_vrand hF hG μ (C (B - s + 1)) (B - s + 1)
        (by omega) (S.traj π B (s - 1) x₀) huns hx.2.2
  /-- Apply the general value bound and simplify its zero slack. -/
  have hv := S.value_bound hF hG B q₀ π hπ (S.Vrand μ) hWint hW1 hW0
    C Qhat ε (fun _ => 0) halong
  simp only [add_zero] at hv
  have hsum :
      (∑ s ∈ Finset.Icc 1 B,
        S.unsolvedMass π B q₀ s * (2 * ε (B - s + 1))) =
        2 * ∑ s ∈ Finset.Icc 1 B,
          S.unsolvedMass π B q₀ s * ε (B - s + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    ring
  rw [hsum] at hv
  simpa only [VerifierSystem.SPrand] using hv

@[blueprint "thm:main-rollout"
  (statement := /-- \emph{Offline regression on rollout labels implies policy improvement}
    (the main theorem with the oracle target $Q_t^*$ replaced by the action value $Q_t^\mu$
    of an arbitrary behaviour policy $\mu$). For each remaining horizon $t=1,\dots,B$ let a
    depth-wise offline value-learning model be given for the target $Q_t^\mu$; the labels
    may be genuine rollouts of $\mu$. Then, with probability at least
    $1-\sum_{t=1}^B\delta_t$, for all $\xi_t$-approximate minimax regression estimators and
    every measurable policy $\hat\pi$ that is greedy for $\widehat Q_t$ over $\mathcal C_t$
    on its relevant states, where moreover $\mu_t(\cdot\mid x)$ is concentrated on the
    candidate actions,
    \[
      \mathrm{SP}_B^{\hat\pi}(q_0)\ \ge\ \mathrm{SP}_B^{\mu}(q_0)
      -2\sum_{s=1}^B\mathbb P_{q_0}^{\hat\pi}(T_{\mathsf G}\ge s)\,\varepsilon_{B-s+1},
    \]
    with $\varepsilon_t$ the value-estimation error of the depth model (approximation,
    coverage, rollout noise, optimization tolerance). -/)]
theorem main_theorem_rollout [PseudoMetricSpace X] [PseudoMetricSpace A]
    [OpensMeasurableSpace (X × A)]
    (hF : Measurable fun z : X × A => S.step z.1 z.2) (hG : MeasurableSet S.solved)
    (B : ℕ) (q₀ : Measure X) [IsProbabilityMeasure q₀]
    (μ : ℕ → Kernel X A) [∀ t, IsMarkovKernel (μ t)]
    (M : ℕ → DepthModel (X × A))
    (hM : ∀ t, 1 ≤ t → t ≤ B → (M t).Valid (S.Qrand μ t))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : ∀ t, Ω → Sample (X × A) (M t).N (M t).m)
    (hD : ∀ t, 1 ≤ t → t ≤ B → AEMeasurable (D t) P ∧ P.map (D t) = (M t).law) :
    P {ω | ¬ ∀ (Qhat : ℕ → X × A → ℝ) (π : ℕ → X → A),
        (∀ t, 1 ≤ t → t ≤ B → IsApproxMinimax (M t).H (M t).ξ (Qhat t) (D t ω)) →
        (∀ t, Measurable (π t)) →
        (S.Along π B q₀ fun t x =>
          IsGreedyAt (M t).C (Qhat t) x (π t x) ∧ μ t x (slice (M t).C x)ᶜ = 0) →
        S.SPrand μ B q₀
            - 2 * ∑ s ∈ Finset.Icc 1 B,
                S.unsolvedMass π B q₀ s * (M (B - s + 1)).eps (S.Qrand μ (B - s + 1))
          ≤ S.SP π B q₀}
      ≤ ENNReal.ofReal (∑ t ∈ Finset.Icc 1 B, (M t).δ) := by
  /-- Step 1: the uniform regression bound for each rollout target fails with probability
  at most $\delta_t$, after pulling the failure event back along the sample. -/
  have hbad : ∀ t, 1 ≤ t → t ≤ B →
      P (D t ⁻¹' {ω' | ¬ ∀ hhat : X × A → ℝ, IsApproxMinimax (M t).H (M t).ξ hhat ω' →
          ∀ z ∈ (M t).C, |hhat z - S.Qrand μ t z| ≤ (M t).eps (S.Qrand μ t)})
        ≤ ENNReal.ofReal (M t).δ := by
    intro t h1 h2
    obtain ⟨hmeas, hlaw⟩ := hD t h1 h2
    refine (Measure.le_map_apply hmeas _).trans ?_
    rw [hlaw]
    exact uniform_regression (M t) (S.Qrand μ t) (hM t h1 h2)
  /-- Step 2: outside the union of the regression failure events, every approximate
  minimax estimator has the required uniform error bound. Greediness, this error bound,
  and concentration of the rollout policy then give policy improvement. -/
  have hsub : {ω | ¬ ∀ (Qhat : ℕ → X × A → ℝ) (π : ℕ → X → A),
        (∀ t, 1 ≤ t → t ≤ B → IsApproxMinimax (M t).H (M t).ξ (Qhat t) (D t ω)) →
        (∀ t, Measurable (π t)) →
        (S.Along π B q₀ fun t x =>
          IsGreedyAt (M t).C (Qhat t) x (π t x) ∧ μ t x (slice (M t).C x)ᶜ = 0) →
        S.SPrand μ B q₀
            - 2 * ∑ s ∈ Finset.Icc 1 B,
                S.unsolvedMass π B q₀ s * (M (B - s + 1)).eps (S.Qrand μ (B - s + 1))
          ≤ S.SP π B q₀}
      ⊆ ⋃ t ∈ Finset.Icc 1 B,
        D t ⁻¹' {ω' | ¬ ∀ hhat : X × A → ℝ, IsApproxMinimax (M t).H (M t).ξ hhat ω' →
          ∀ z ∈ (M t).C, |hhat z - S.Qrand μ t z| ≤ (M t).eps (S.Qrand μ t)} := by
    intro ω hω
    by_contra hnot
    have herr : ∀ t, 1 ≤ t → t ≤ B → ∀ hhat : X × A → ℝ,
        IsApproxMinimax (M t).H (M t).ξ hhat (D t ω) →
        ∀ z ∈ (M t).C, |hhat z - S.Qrand μ t z| ≤ (M t).eps (S.Qrand μ t) := by
      intro t h1 h2
      by_contra hc
      exact hnot (Set.mem_iUnion₂.2 ⟨t, Finset.mem_Icc.2 ⟨h1, h2⟩, hc⟩)
    refine hω fun Qhat π hmin hπ hal => ?_
    have hal' : S.Along π B q₀ fun t x =>
        IsGreedyAt (M t).C (Qhat t) x (π t x) ∧
          (∀ a, (x, a) ∈ (M t).C →
            |Qhat t (x, a) - S.Qrand μ t (x, a)| ≤ (M t).eps (S.Qrand μ t)) ∧
          μ t x (slice (M t).C x)ᶜ = 0 := by
      unfold Along at hal ⊢
      filter_upwards [hal] with x₀ hx₀ s hs1 hsB hhit
      obtain ⟨hg, hsupp⟩ := hx₀ s hs1 hsB hhit
      have h1 : 1 ≤ B - s + 1 := Nat.le_add_left 1 _
      have h2 : B - s + 1 ≤ B := by omega
      exact ⟨hg, fun a ha => herr _ h1 h2 _ (hmin _ h1 h2) _ ha, hsupp⟩
    exact S.policy_improvement_bound hF hG B q₀ π hπ μ (fun t => (M t).C) Qhat
      (fun t => (M t).eps (S.Qrand μ t)) hal'
  /-- Step 3: apply the union bound over the depth-wise failure events. -/
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun t ht =>
    (hM t (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2).δ_pos.le]
  exact Finset.sum_le_sum fun t ht => hbad t (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2

end LeanStatProve.VerifierSystem
