import LeanStatProve.Regret.OneStep
import LeanStatProve.Regret.Basic
import LeanStatProve.MDP.Measurability
import LeanStatProve.MDP.Length

/-!
# Occupancy-sensitive provability bound (`thm:app-occupancy`)

Also the exact-recovery strengthening that is specific to the deterministic setting:
since `Q_t^*` is `{0,1}`-valued, an error level below `1/2` cannot change the ranking of
the candidate actions.
-/

open MeasureTheory Set

namespace LeanStatProve.VerifierSystem

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (S : VerifierSystem X A)

omit [MeasurableSpace X] [MeasurableSpace A] in
@[blueprint "lem:onestep-qstar"
  (statement := /-- \emph{One-step regret under candidate retention.} If $\hat a$ is greedy
    for $\widehat Q$ at $x$ over $\mathcal C$,
    $|\widehat Q-Q_t^*|\le\varepsilon$ on the slice of $\mathcal C$ at $x$ and candidate
    retention holds at $(x,t)$, then $Q_t^*(x,a)-Q_t^*(x,\hat a)\le 2\varepsilon$ for
    \emph{every} action $a\in\mathcal A$ (not only the candidates). -/)]
theorem onestep_regret_le {C : Set (X × A)} {Qhat : X × A → ℝ} {t : ℕ} {x : X} {ahat : A}
    {ε : ℝ} (hg : IsGreedyAt C Qhat x ahat)
    (herr : ∀ a, (x, a) ∈ C → |Qhat (x, a) - S.Qstar t (x, a)| ≤ ε)
    (hret : S.Retains C t x) (a : A) :
    S.Qstar t (x, a) - S.Qstar t (x, ahat) ≤ 2 * ε := by
  /-- Let $a^*$ be the retained Bellman-optimal candidate: $Q_t^*(x,a)\le Q_t^*(x,a^*)$, and
  $Q_t^*(x,a^*)-Q_t^*(x,\hat a)\le 2\varepsilon$ by the one-step lemma. -/
  obtain ⟨astar, hC, hmax⟩ := hret
  have h1 := (hg.regret_le herr).1 astar hC
  have h2 := hmax a
  linarith

omit [MeasurableSpace X] [MeasurableSpace A] in
@[blueprint "lem:regret-pointwise"
  (statement := /-- \emph{Pointwise telescoping.} Fix an initial state $x_0$ and suppose that
    at every state $X_{s-1}$ visited before solution ($T_{\mathsf G}\ge s$, $1\le s\le B$),
    with $t=B-s+1$: the action $\pi_t(X_{s-1})$ is greedy for $\widehat Q_t$ over
    $\mathcal C_t$, $|\widehat Q_t-Q_t^*|\le\varepsilon_t$ on the slice of $\mathcal C_t$,
    and candidate retention holds. Then
    \[
      V_B^*(x_0)-V_B^{\pi}(x_0)\le
      2\sum_{s=1}^B\mathbf 1[T_{\mathsf G}(x_0)\ge s]\,\varepsilon_{B-s+1}.
    \]
    The sum stops at the hitting time because $V_t^*-V_t^\pi$ vanishes on $\mathsf G$; the
    solved set need not be absorbing. -/)]
theorem regret_pointwise (π : ℕ → X → A) (B : ℕ) (C : ℕ → Set (X × A))
    (Qhat : ℕ → X × A → ℝ) (ε : ℕ → ℝ) (x₀ : X)
    (h : ∀ s : ℕ, 1 ≤ s → s ≤ B → (s : ℕ∞) ≤ S.hit π B x₀ →
      IsGreedyAt (C (B - s + 1)) (Qhat (B - s + 1)) (S.traj π B (s - 1) x₀)
          (π (B - s + 1) (S.traj π B (s - 1) x₀)) ∧
        (∀ a, (S.traj π B (s - 1) x₀, a) ∈ C (B - s + 1) →
          |Qhat (B - s + 1) (S.traj π B (s - 1) x₀, a)
            - S.Qstar (B - s + 1) (S.traj π B (s - 1) x₀, a)| ≤ ε (B - s + 1)) ∧
        S.Retains (C (B - s + 1)) (B - s + 1) (S.traj π B (s - 1) x₀)) :
    S.Vstar B x₀ - S.Vpi π B x₀ ≤
      2 * ∑ s ∈ Finset.Icc 1 B,
        {x | (s : ℕ∞) ≤ S.hit π B x}.indicator (fun _ => (1 : ℝ)) x₀ * ε (B - s + 1) := by
  /-- Step 1: at every visited unsolved state $X_{s-1}$ the one-step regret
  $Q_t^*(X_{s-1},a)-Q_t^*(X_{s-1},\pi_t(X_{s-1}))$ is at most $2\varepsilon_t$ for every
  action $a$, by the one-step lemma and candidate retention. -/
  have hstep : ∀ s : ℕ, 1 ≤ s → s ≤ B → (s : ℕ∞) ≤ S.hit π B x₀ → ∀ a,
      S.Qstar (B - s + 1) (S.traj π B (s - 1) x₀, a)
        - S.Qstar (B - s + 1)
            (S.traj π B (s - 1) x₀, π (B - s + 1) (S.traj π B (s - 1) x₀))
        ≤ 2 * ε (B - s + 1) := fun s h1 h2 h3 a =>
    S.onestep_regret_le (h s h1 h2 h3).1 (h s h1 h2 h3).2.1 (h s h1 h2 h3).2.2 a
  /-- Step 2: telescope along the trajectory up to the hitting time: with
  $D_t:=V_t^*-V_t^\pi$, at an unsolved state $x$ one has
  $D_t(x)\le[\sup_aQ_t^*(x,a)-Q_t^*(x,\pi_t(x))]+D_{t-1}(F(x,\pi_t(x)))$ by the Bellman
  recursion and policy evaluation, $D_t$ vanishes on $\mathsf G$ and $D_0=0$. -/
  have htel := S.regret_telescope π B (fun s => 2 * ε (B - s + 1)) x₀ hstep
  refine htel.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

@[blueprint "thm:app-occupancy"
  (statement := /-- \emph{Occupancy-sensitive provability bound.} Let $\pi$ be a measurable
    deterministic policy. Assume that on the relevant states of $\pi$ (the states $X_{s-1}$
    visited before solution, with $t=B-s+1$): $\pi_t(x)$ is greedy for $\widehat Q_t$ over
    $\mathcal C_t$,
    \[
      \sup_{a:(x,a)\in\mathcal C_t}|\widehat Q_t(x,a)-Q_t^*(x,a)|\le\varepsilon_t ,
    \]
    and the candidate-retention condition holds (an action $a_t^*(x)$ with
    $(x,a_t^*(x))\in\mathcal C_t$ and $Q_t^*(x,a_t^*(x))=\sup_{a\in\mathcal A}Q_t^*(x,a)$).
    Then
    \[
      \mathrm{SP}_B^{\pi}(q_0)\ \ge\ \mathrm{SP}_B^*(q_0)
      -2\sum_{s=1}^B\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)\,\varepsilon_{B-s+1}.
    \] -/)]
theorem occupancy_bound (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (B : ℕ) (hV : MeasurableSet {x | S.Reach B x})
    (q₀ : Measure X) [IsProbabilityMeasure q₀]
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t))
    (C : ℕ → Set (X × A)) (Qhat : ℕ → X × A → ℝ) (ε : ℕ → ℝ)
    (h : S.Along π B q₀ fun t x =>
      IsGreedyAt (C t) (Qhat t) x (π t x) ∧
        (∀ a, (x, a) ∈ C t → |Qhat t (x, a) - S.Qstar t (x, a)| ≤ ε t) ∧
        S.Retains (C t) t x) :
    S.OccupancyBound π B q₀ ε := by
  unfold OccupancyBound
  /-- Step 1: by the pointwise telescoping lemma, for $q_0$-almost every $x_0$,
  $V_B^*(x_0)-V_B^\pi(x_0)\le\sum_{s=1}^B\mathbf 1[T_{\mathsf G}(x_0)\ge s]\,
  2\varepsilon_{B-s+1}$. -/
  have hae : ∀ᵐ x₀ ∂q₀, S.Vstar B x₀ - S.Vpi π B x₀ ≤
      ∑ s ∈ Finset.Icc 1 B, {x | (s : ℕ∞) ≤ S.hit π B x}.indicator (fun _ => (1 : ℝ)) x₀
        * (2 * ε (B - s + 1)) := by
    unfold Along at h
    filter_upwards [h] with x₀ hx₀
    refine (S.regret_pointwise π B C Qhat ε x₀ hx₀).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  /-- Step 2: integrate with respect to $q_0$; the events $\{T_{\mathsf G}\ge s\}$ are
  measurable and $\int\mathbf 1[T_{\mathsf G}\ge s]\,\mathrm dq_0
  =\mathbb P_{q_0}^\pi(T_{\mathsf G}\ge s)$. -/
  have hint : S.SPstar B q₀ - ∑ s ∈ Finset.Icc 1 B,
      q₀.real {x | (s : ℕ∞) ≤ S.hit π B x} * (2 * ε (B - s + 1)) ≤ S.SP π B q₀ :=
    S.sp_ge_of_ae_le hF hG B hV q₀ π hπ (fun s => {x | (s : ℕ∞) ≤ S.hit π B x})
      (fun s => (S.measurableSet_le_hit hF hG π hπ B s).1) (fun s => 2 * ε (B - s + 1)) hae
  have heq : ∑ s ∈ Finset.Icc 1 B, q₀.real {x | (s : ℕ∞) ≤ S.hit π B x} * (2 * ε (B - s + 1))
      = 2 * ∑ s ∈ Finset.Icc 1 B, S.unsolvedMass π B q₀ s * ε (B - s + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold unsolvedMass
    ring
  rw [← heq]
  exact hint

@[blueprint "thm:exact"
  (statement := /-- \emph{Exact recovery below error $1/2$} (not in the paper). In the
    situation of the occupancy-sensitive bound, the steps with $\varepsilon_t<1/2$ contribute
    nothing, because $Q_t^*$ is $\{0,1\}$-valued:
    \[
      \mathrm{SP}_B^{\pi}(q_0)\ \ge\ \mathrm{SP}_B^*(q_0)
      -\sum_{s=1}^B\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)\,
        \mathbf 1[\varepsilon_{B-s+1}\ge 1/2].
    \]
    In particular, if $\varepsilon_t<1/2$ for all $t=1,\dots,B$, then
    $\mathrm{SP}_B^{\pi}(q_0)=\mathrm{SP}_B^*(q_0)$. -/)]
theorem exact_recovery (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (B : ℕ) (hV : MeasurableSet {x | S.Reach B x})
    (q₀ : Measure X) [IsProbabilityMeasure q₀]
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t))
    (C : ℕ → Set (X × A)) (Qhat : ℕ → X × A → ℝ) (ε : ℕ → ℝ)
    (h : S.Along π B q₀ fun t x =>
      IsGreedyAt (C t) (Qhat t) x (π t x) ∧
        (∀ a, (x, a) ∈ C t → |Qhat t (x, a) - S.Qstar t (x, a)| ≤ ε t) ∧
        S.Retains (C t) t x) :
    (S.SPstar B q₀
        - ∑ s ∈ Finset.Icc 1 B,
            (if ε (B - s + 1) < 1 / 2 then 0 else S.unsolvedMass π B q₀ s)
      ≤ S.SP π B q₀) ∧
      ((∀ t, 1 ≤ t → t ≤ B → ε t < 1 / 2) → S.SP π B q₀ = S.SPstar B q₀) := by
  /-- Step 1: at a visited unsolved state the one-step regret
  $Q_t^*(x,a)-Q_t^*(x,\pi_t(x))$ is at most $2\varepsilon_t$; it is a difference of two
  numbers in $\{0,1\}$, hence it is $\le 0$ when $\varepsilon_t<1/2$, and $\le 1$ in
  general. The telescoping lemma gives, for $q_0$-almost every $x_0$,
  $V_B^*(x_0)-V_B^\pi(x_0)\le\sum_{s=1}^B\mathbf 1[T_{\mathsf G}(x_0)\ge s]\,
  \mathbf 1[\varepsilon_{B-s+1}\ge 1/2]$. -/
  have hae : ∀ᵐ x₀ ∂q₀, S.Vstar B x₀ - S.Vpi π B x₀ ≤
      ∑ s ∈ Finset.Icc 1 B, {x | (s : ℕ∞) ≤ S.hit π B x}.indicator (fun _ => (1 : ℝ)) x₀
        * (if ε (B - s + 1) < 1 / 2 then 0 else 1) := by
    unfold Along at h
    filter_upwards [h] with x₀ hx₀
    have hstep : ∀ s : ℕ, 1 ≤ s → s ≤ B → (s : ℕ∞) ≤ S.hit π B x₀ → ∀ a,
        S.Qstar (B - s + 1) (S.traj π B (s - 1) x₀, a)
          - S.Qstar (B - s + 1)
              (S.traj π B (s - 1) x₀, π (B - s + 1) (S.traj π B (s - 1) x₀))
          ≤ (if ε (B - s + 1) < 1 / 2 then 0 else 1) := by
      intro s h1 h2 h3 a
      obtain ⟨hg, herr, hret⟩ := hx₀ s h1 h2 h3
      have h2ε := S.onestep_regret_le hg herr hret a
      have ha := S.qstar_eq_zero_or_one (B - s + 1) (S.traj π B (s - 1) x₀, a)
      have hb := S.qstar_eq_zero_or_one (B - s + 1)
        (S.traj π B (s - 1) x₀, π (B - s + 1) (S.traj π B (s - 1) x₀))
      split_ifs with hlt
      · rcases ha with ha | ha <;> rcases hb with hb | hb <;> linarith
      · rcases ha with ha | ha <;> rcases hb with hb | hb <;> linarith
    exact S.regret_telescope π B (fun s => if ε (B - s + 1) < 1 / 2 then 0 else 1) x₀ hstep
  /-- Step 2: integrate with respect to $q_0$. -/
  have hint : S.SPstar B q₀ - ∑ s ∈ Finset.Icc 1 B,
      q₀.real {x | (s : ℕ∞) ≤ S.hit π B x} * (if ε (B - s + 1) < 1 / 2 then 0 else 1)
        ≤ S.SP π B q₀ :=
    S.sp_ge_of_ae_le hF hG B hV q₀ π hπ (fun s => {x | (s : ℕ∞) ≤ S.hit π B x})
      (fun s => (S.measurableSet_le_hit hF hG π hπ B s).1)
      (fun s => if ε (B - s + 1) < 1 / 2 then 0 else 1) hae
  have heq : ∑ s ∈ Finset.Icc 1 B,
      q₀.real {x | (s : ℕ∞) ≤ S.hit π B x} * (if ε (B - s + 1) < 1 / 2 then 0 else 1)
      = ∑ s ∈ Finset.Icc 1 B,
          (if ε (B - s + 1) < 1 / 2 then 0 else S.unsolvedMass π B q₀ s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [unsolvedMass]
  have hmain : S.SPstar B q₀
      - ∑ s ∈ Finset.Icc 1 B,
          (if ε (B - s + 1) < 1 / 2 then 0 else S.unsolvedMass π B q₀ s)
      ≤ S.SP π B q₀ := by
    rw [← heq]
    exact hint
  refine ⟨hmain, fun hsmall => le_antisymm ?_ ?_⟩
  · /-- Step 3: $\mathrm{SP}_B^\pi\le\mathrm{SP}_B^*$ always, since $V_B^\pi\le V_B^*$. -/
    unfold SP SPstar
    exact integral_mono (S.integrable_vpi hF hG π hπ B q₀) (S.integrable_vstar B hV q₀)
      (S.vpi_le_vstar π B)
  · /-- Step 4: if $\varepsilon_t<1/2$ for all $t=1,\dots,B$, every term of the sum
    vanishes. -/
    have hzero : ∑ s ∈ Finset.Icc 1 B,
        (if ε (B - s + 1) < 1 / 2 then 0 else S.unsolvedMass π B q₀ s) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs' := Finset.mem_Icc.mp hs
      have hlt := hsmall (B - s + 1) (by omega) (by omega)
      split_ifs
      rfl
    rw [hzero, sub_zero] at hmain
    exact hmain

end LeanStatProve.VerifierSystem
