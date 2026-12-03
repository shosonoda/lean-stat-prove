import LeanStatProve.Regret.Margin
import LeanStatProve.Setting.Extensions

/-!
# The regret analysis for a general reference value (beyond the paper)

The telescoping argument of the occupancy-sensitive bound only uses that the reference value
`W_t` is at most `1` on solved states, at most `0` at horizon `0` on unsolved states, and
*improvable inside the candidate set*: `W_t(x) ≤ W_{t-1}(F(x,a)) + η_t` for some candidate
action. This covers the optimal value `V^*` (candidate retention, possibly only
`η_t`-optimal, as in the remark after Assumption 1 of the paper) and the value `V^μ` of an
arbitrary rollout policy (approximate policy improvement).
-/

open MeasureTheory Set
open scoped ENNReal

namespace LeanStatProve.VerifierSystem

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (S : VerifierSystem X A)

omit [MeasurableSpace X] [MeasurableSpace A] in
@[blueprint "lem:value-gap-telescope"
  (statement := /-- \emph{Telescoping for a reference value with general one-step bounds.}
    Let $W$ satisfy $W_t\le 1$ on $\mathsf G$ and $W_0\le 0$ off $\mathsf G$. Fix $x_0$ and
    numbers $r_1,\dots,r_B$, and suppose that at every state $X_{s-1}$ visited before
    solution ($T_{\mathsf G}\ge s$, $1\le s\le B$), with $t=B-s+1$,
    $W_t(X_{s-1})-Q^W_t(X_{s-1},\pi_t(X_{s-1}))\le r_s$. Then
    \[
      W_B(x_0)-V_B^\pi(x_0)\le\sum_{s=1}^B\mathbf 1[T_{\mathsf G}(x_0)\ge s]\,r_s .
    \] -/)]
theorem value_gap_telescope (W : ℕ → X → ℝ) (hW1 : ∀ t x, x ∈ S.solved → W t x ≤ 1)
    (hW0 : ∀ x, x ∉ S.solved → W 0 x ≤ 0)
    (π : ℕ → X → A) (B : ℕ) (r : ℕ → ℝ) (x₀ : X)
    (h : ∀ s : ℕ, 1 ≤ s → s ≤ B → (s : ℕ∞) ≤ S.hit π B x₀ →
      W (B - s + 1) (S.traj π B (s - 1) x₀)
        - S.lookahead W (B - s + 1)
            (S.traj π B (s - 1) x₀, π (B - s + 1) (S.traj π B (s - 1) x₀))
        ≤ r s) :
    W B x₀ - S.Vpi π B x₀ ≤
      ∑ s ∈ Finset.Icc 1 B,
        {x | (s : ℕ∞) ≤ S.hit π B x}.indicator (fun _ => (1 : ℝ)) x₀ * r s := by
  /-- We prove, by induction on the remaining horizon $n=B-s$, that if
  $T_{\mathsf G}(x_0)\ge s$ then
  $W_n(X_s)-V_n^\pi(X_s)\le\sum_{k=s+1}^B\mathbf 1[T_{\mathsf G}(x_0)\ge k]\,r_k$;
  the claim is the case $s=0$. -/
  have key : ∀ n s : ℕ, s + n = B → (s : ℕ∞) ≤ S.hit π B x₀ →
      W n (S.traj π B s x₀) - S.Vpi π n (S.traj π B s x₀) ≤
        ∑ k ∈ Finset.Icc (s + 1) B,
          {x | (k : ℕ∞) ≤ S.hit π B x}.indicator (fun _ => (1 : ℝ)) x₀ * r k := by
    intro n
    induction n with
    | zero =>
      /-- For $n=0$ the sum is empty and $V_0^\pi=\mathbf 1_{\mathsf G}$: on $\mathsf G$,
      $W_0\le 1=V_0^\pi$; off $\mathsf G$, $W_0\le 0=V_0^\pi$. -/
      intro s hs _
      have hempty : Finset.Icc (s + 1) B = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, (S.vpi_rec π).1]
      by_cases hG : S.traj π B s x₀ ∈ S.solved
      · rw [Set.indicator_of_mem hG]
        have := hW1 0 _ hG
        linarith
      · rw [Set.indicator_of_notMem hG]
        have := hW0 _ hG
        linarith
    | succ n ih =>
      intro s hs hhit
      have hsB : s + 1 ≤ B := by omega
      have hBs : B - s = n + 1 := by omega
      have hnext : S.traj π B (s + 1) x₀ =
          S.step (S.traj π B s x₀) (π (n + 1) (S.traj π B s x₀)) := by
        rw [← hBs]; rfl
      by_cases hG : S.traj π B s x₀ ∈ S.solved
      · /-- If $X_s\in\mathsf G$, then $V_{n+1}^\pi(X_s)=1\ge W_{n+1}(X_s)$ and
        $T_{\mathsf G}(x_0)\le s$, so that every indicator in the sum vanishes. -/
        have h1 : W (n + 1) (S.traj π B s x₀) ≤ 1 := hW1 _ _ hG
        have h2 : 1 ≤ S.Vpi π (n + 1) (S.traj π B s x₀) := by
          rw [(S.vpi_rec π).2, Set.indicator_of_mem hG]
          exact le_max_left _ _
        have hsum : ∑ k ∈ Finset.Icc (s + 1) B,
            {x | (k : ℕ∞) ≤ S.hit π B x}.indicator (fun _ => (1 : ℝ)) x₀ * r k = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk' : s + 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hnot : x₀ ∉ {x | (k : ℕ∞) ≤ S.hit π B x} := fun hmem =>
            (S.le_hit_iff π B k x₀).mp hmem s (by omega) hG
          rw [Set.indicator_of_notMem hnot, zero_mul]
        rw [hsum]
        linarith
      · /-- If $X_s\notin\mathsf G$, then $T_{\mathsf G}(x_0)\ge s+1$. By the one-step bound,
        $W_{n+1}(X_s)\le Q^W_{n+1}(X_s,\pi_{n+1}(X_s))+r_{s+1}=W_n(X_{s+1})+r_{s+1}$, while
        $V_{n+1}^\pi(X_s)\ge V_n^\pi(X_{s+1})$ by policy evaluation; conclude by the induction
        hypothesis at $s+1$. -/
        have hhit' : ((s + 1 : ℕ) : ℕ∞) ≤ S.hit π B x₀ := by
          refine (S.le_hit_iff π B (s + 1) x₀).mpr fun k hk => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
          · exact (S.le_hit_iff π B s x₀).mp hhit k hk'
          · exact hG
        have hidx : B - (s + 1) + 1 = n + 1 := by omega
        have hstep : W (n + 1) (S.traj π B s x₀)
            - S.lookahead W (n + 1) (S.traj π B s x₀, π (n + 1) (S.traj π B s x₀))
            ≤ r (s + 1) := by
          have h' := h (s + 1) (by omega) hsB hhit'
          rw [hidx, Nat.add_sub_cancel] at h'
          exact h'
        have hQ : S.lookahead W (n + 1) (S.traj π B s x₀, π (n + 1) (S.traj π B s x₀)) =
            W n (S.traj π B (s + 1) x₀) := by
          rw [hnext]; rfl
        have hP : S.Vpi π n (S.traj π B (s + 1) x₀) ≤
            S.Vpi π (n + 1) (S.traj π B s x₀) := by
          rw [(S.vpi_rec π).2, hnext]
          exact le_max_right _ _
        have hih := ih (s + 1) (by omega) hhit'
        have hsplit : Finset.Icc (s + 1) B = insert (s + 1) (Finset.Icc (s + 1 + 1) B) := by
          ext k
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        have hmem : x₀ ∈ {x | ((s + 1 : ℕ) : ℕ∞) ≤ S.hit π B x} := hhit'
        rw [hsplit, Finset.sum_insert (by simp), Set.indicator_of_mem hmem, one_mul]
        linarith
  have h0 := key B 0 (by omega) (by simp)
  rw [zero_add] at h0
  exact h0

@[blueprint "lem:value-ge-of-ae-le"
  (statement := /-- \emph{Integration of a pointwise value-gap bound.} Let $w$ be
    $q_0$-integrable, $M_1,\dots,M_B$ measurable sets and $c_1,\dots,c_B$ real numbers. If
    $w(x_0)-V_B^\pi(x_0)\le\sum_{s=1}^B\mathbf 1[x_0\in M_s]\,c_s$ for $q_0$-almost every
    $x_0$, then
    $\mathrm{SP}_B^\pi(q_0)\ge\mathbb E_{q_0}[w(X)]-\sum_{s=1}^Bq_0(M_s)\,c_s$. -/)]
theorem integral_sub_le_sp_of_ae_le (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (B : ℕ) (q₀ : Measure X) [IsFiniteMeasure q₀]
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t))
    (w : X → ℝ) (hw : Integrable w q₀)
    (M : ℕ → Set X) (hM : ∀ s, MeasurableSet (M s)) (c : ℕ → ℝ)
    (h : ∀ᵐ x₀ ∂q₀, w x₀ - S.Vpi π B x₀ ≤
      ∑ s ∈ Finset.Icc 1 B, (M s).indicator (fun _ => (1 : ℝ)) x₀ * c s) :
    ∫ x, w x ∂q₀ - ∑ s ∈ Finset.Icc 1 B, q₀.real (M s) * c s ≤ S.SP π B q₀ := by
  /-- $V_B^\pi$ is bounded and measurable, hence integrable, and
  $\mathbb E_{q_0}[w]-\mathrm{SP}_B^\pi(q_0)=\int(w-V_B^\pi)\,\mathrm dq_0$. -/
  have hiP : Integrable (S.Vpi π B) q₀ := S.integrable_vpi hF hG π hπ B q₀
  have hterm : ∀ s ∈ Finset.Icc 1 B,
      Integrable (fun x => (M s).indicator (fun _ => (1 : ℝ)) x * c s) q₀ := fun s _ =>
    ((integrable_const (1 : ℝ)).indicator (hM s)).mul_const (c s)
  /-- The integral of the right-hand side is $\sum_sq_0(M_s)c_s$. -/
  have hsum : ∫ x, ∑ s ∈ Finset.Icc 1 B, (M s).indicator (fun _ => (1 : ℝ)) x * c s ∂q₀
      = ∑ s ∈ Finset.Icc 1 B, q₀.real (M s) * c s := by
    rw [integral_finsetSum _ hterm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_mul_const, integral_indicator_const _ (hM s), smul_eq_mul, mul_one]
  /-- Conclude by monotonicity of the integral. -/
  have hle : ∫ x, (w x - S.Vpi π B x) ∂q₀ ≤
      ∫ x, ∑ s ∈ Finset.Icc 1 B, (M s).indicator (fun _ => (1 : ℝ)) x * c s ∂q₀ :=
    integral_mono_ae (hw.sub hiP) (integrable_finsetSum _ hterm) h
  rw [integral_sub hw hiP, hsum] at hle
  unfold SP
  linarith

omit [MeasurableSpace X] [MeasurableSpace A] in
@[blueprint "lem:value-gap-pointwise"
  (statement := /-- \emph{Pointwise telescoping for a reference value.} Let $W$ satisfy
    $W_t\le 1$ on $\mathsf G$ and $W_0\le 0$ off $\mathsf G$. Fix $x_0$ and suppose that at
    every state $X_{s-1}$ visited before solution, with $t=B-s+1$: $\pi_t(X_{s-1})$ is greedy
    for $\widehat Q_t$ over $\mathcal C_t$, $|\widehat Q_t-Q^W_t|\le\varepsilon_t$ on the
    slice, and $W$ is improvable inside $\mathcal C_t$ up to $\eta_t$. Then
    \[
      W_B(x_0)-V_B^\pi(x_0)\le\sum_{s=1}^B\mathbf 1[T_{\mathsf G}(x_0)\ge s]\,
        (2\varepsilon_{B-s+1}+\eta_{B-s+1}).
    \] -/)]
theorem value_gap_pointwise (W : ℕ → X → ℝ) (hW1 : ∀ t x, x ∈ S.solved → W t x ≤ 1)
    (hW0 : ∀ x, x ∉ S.solved → W 0 x ≤ 0)
    (π : ℕ → X → A) (B : ℕ) (C : ℕ → Set (X × A)) (Qhat : ℕ → X × A → ℝ) (ε η : ℕ → ℝ)
    (x₀ : X)
    (h : ∀ s : ℕ, 1 ≤ s → s ≤ B → (s : ℕ∞) ≤ S.hit π B x₀ →
      IsGreedyAt (C (B - s + 1)) (Qhat (B - s + 1)) (S.traj π B (s - 1) x₀)
          (π (B - s + 1) (S.traj π B (s - 1) x₀)) ∧
        (∀ a, (S.traj π B (s - 1) x₀, a) ∈ C (B - s + 1) →
          |Qhat (B - s + 1) (S.traj π B (s - 1) x₀, a)
            - S.lookahead W (B - s + 1) (S.traj π B (s - 1) x₀, a)| ≤ ε (B - s + 1)) ∧
        S.ImprovableAt W (C (B - s + 1)) (η (B - s + 1)) (B - s + 1)
          (S.traj π B (s - 1) x₀)) :
    W B x₀ - S.Vpi π B x₀ ≤
      ∑ s ∈ Finset.Icc 1 B,
        {x | (s : ℕ∞) ≤ S.hit π B x}.indicator (fun _ => (1 : ℝ)) x₀
          * (2 * ε (B - s + 1) + η (B - s + 1)) := by
  /-- Step 1: at every visited unsolved state $x=X_{s-1}$, with $t=B-s+1$, let $a^\circ$ be
  the candidate action given by improvability: $W_t(x)\le Q^W_t(x,a^\circ)+\eta_t$. By the
  one-step lemma applied to the score $Q^W_t$,
  $Q^W_t(x,a^\circ)\le Q^W_t(x,\pi_t(x))+2\varepsilon_t$. Hence
  $W_t(x)-Q^W_t(x,\pi_t(x))\le 2\varepsilon_t+\eta_t$. -/
  have hstep : ∀ s : ℕ, 1 ≤ s → s ≤ B → (s : ℕ∞) ≤ S.hit π B x₀ →
      W (B - s + 1) (S.traj π B (s - 1) x₀)
        - S.lookahead W (B - s + 1)
            (S.traj π B (s - 1) x₀, π (B - s + 1) (S.traj π B (s - 1) x₀))
        ≤ 2 * ε (B - s + 1) + η (B - s + 1) := by
    intro s h1 h2 h3
    obtain ⟨hg, herr, a, haC, ha⟩ := h s h1 h2 h3
    have ha' : W (B - s + 1) (S.traj π B (s - 1) x₀) ≤
        S.lookahead W (B - s + 1) (S.traj π B (s - 1) x₀, a) + η (B - s + 1) := ha
    have h4 := (hg.regret_le herr).1 a haC
    linarith
  /-- Step 2: telescope along the trajectory up to the hitting time, with
  $D_t:=W_t-V_t^\pi$: at an unsolved state $x$,
  $D_t(x)\le[W_t(x)-Q^W_t(x,\pi_t(x))]+D_{t-1}(F(x,\pi_t(x)))$ by policy evaluation,
  $D_t\le 0$ on $\mathsf G$ and $D_0\le 0$. -/
  exact S.value_gap_telescope W hW1 hW0 π B
    (fun s => 2 * ε (B - s + 1) + η (B - s + 1)) x₀ hstep

@[blueprint "thm:value-bound"
  (statement := /-- \emph{Occupancy-sensitive bound for a reference value} (generalizes the
    occupancy-sensitive provability bound). Let $W$ be integrable at horizon $B$, with
    $W_t\le 1$ on $\mathsf G$ and $W_0\le 0$ off $\mathsf G$, and let $\pi$ be a measurable
    policy. Assume that on the relevant states of $\pi$: $\pi_t(x)$ is greedy for
    $\widehat Q_t$ over $\mathcal C_t$, $|\widehat Q_t-Q^W_t|\le\varepsilon_t$ on the slice,
    and $W$ is improvable inside $\mathcal C_t$ up to $\eta_t$. Then
    \[
      \mathrm{SP}_B^{\pi}(q_0)\ \ge\ \mathbb E_{q_0}[W_B(X)]
      -\sum_{s=1}^B\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)\,
        (2\varepsilon_{B-s+1}+\eta_{B-s+1}).
    \] -/)]
theorem value_bound (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (B : ℕ) (q₀ : Measure X) [IsProbabilityMeasure q₀]
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t))
    (W : ℕ → X → ℝ) (hWint : Integrable (W B) q₀)
    (hW1 : ∀ t x, x ∈ S.solved → W t x ≤ 1) (hW0 : ∀ x, x ∉ S.solved → W 0 x ≤ 0)
    (C : ℕ → Set (X × A)) (Qhat : ℕ → X × A → ℝ) (ε η : ℕ → ℝ)
    (h : S.Along π B q₀ fun t x =>
      IsGreedyAt (C t) (Qhat t) x (π t x) ∧
        (∀ a, (x, a) ∈ C t → |Qhat t (x, a) - S.lookahead W t (x, a)| ≤ ε t) ∧
        S.ImprovableAt W (C t) (η t) t x) :
    ∫ x, W B x ∂q₀
        - ∑ s ∈ Finset.Icc 1 B,
            S.unsolvedMass π B q₀ s * (2 * ε (B - s + 1) + η (B - s + 1))
      ≤ S.SP π B q₀ := by
  /-- Step 1: by the pointwise telescoping lemma, for $q_0$-almost every $x_0$,
  $W_B(x_0)-V_B^\pi(x_0)\le\sum_{s=1}^B\mathbf 1[T_{\mathsf G}(x_0)\ge s]\,
  (2\varepsilon_{B-s+1}+\eta_{B-s+1})$. -/
  have hae : ∀ᵐ x₀ ∂q₀, W B x₀ - S.Vpi π B x₀ ≤
      ∑ s ∈ Finset.Icc 1 B, {x | (s : ℕ∞) ≤ S.hit π B x}.indicator (fun _ => (1 : ℝ)) x₀
        * (2 * ε (B - s + 1) + η (B - s + 1)) := by
    unfold Along at h
    filter_upwards [h] with x₀ hx₀
    exact S.value_gap_pointwise W hW1 hW0 π B C Qhat ε η x₀ hx₀
  /-- Step 2: integrate with respect to $q_0$; the events $\{T_{\mathsf G}\ge s\}$ are
  measurable and $\int\mathbf 1[T_{\mathsf G}\ge s]\,\mathrm dq_0
  =\mathbb P_{q_0}^\pi(T_{\mathsf G}\ge s)$. -/
  have hint : ∫ x, W B x ∂q₀ - ∑ s ∈ Finset.Icc 1 B,
      q₀.real {x | (s : ℕ∞) ≤ S.hit π B x} * (2 * ε (B - s + 1) + η (B - s + 1))
        ≤ S.SP π B q₀ :=
    S.integral_sub_le_sp_of_ae_le hF hG B q₀ π hπ (W B) hWint
      (fun s => {x | (s : ℕ∞) ≤ S.hit π B x})
      (fun s => (S.measurableSet_le_hit hF hG π hπ B s).1)
      (fun s => 2 * ε (B - s + 1) + η (B - s + 1)) hae
  unfold unsolvedMass
  exact hint

@[blueprint "thm:value-bound-margin"
  (statement := /-- \emph{Fast rate for a reference value.} In the situation of the previous
    theorem with $\eta=0$, assume $W_t\le 1$ everywhere, $\varepsilon_t\ge 0$, and the margin
    condition for the lookahead score $Q^W$ with constants $C_\Delta,\beta\ge 0$. Then
    \[
      \mathrm{SP}_B^{\pi}(q_0)\ \ge\ \mathbb E_{q_0}[W_B(X)]
      -C_\Delta\sum_{s=1}^B\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)\,
        (2\varepsilon_{B-s+1})^{\beta+1}.
    \] -/)]
theorem value_bound_margin (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (B : ℕ) (q₀ : Measure X) [IsProbabilityMeasure q₀]
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t))
    (W : ℕ → X → ℝ) (hWint : Integrable (W B) q₀)
    (hW1 : ∀ t x, W t x ≤ 1) (hW0 : ∀ x, x ∉ S.solved → W 0 x ≤ 0)
    (C : ℕ → Set (X × A)) (Qhat : ℕ → X × A → ℝ) (ε : ℕ → ℝ)
    (hε : ∀ t, 1 ≤ t → t ≤ B → 0 ≤ ε t)
    (h : S.Along π B q₀ fun t x =>
      IsGreedyAt (C t) (Qhat t) x (π t x) ∧
        (∀ a, (x, a) ∈ C t → |Qhat t (x, a) - S.lookahead W t (x, a)| ≤ ε t) ∧
        S.ImprovableAt W (C t) 0 t x)
    (CΔ β : ℝ) (hCΔ : 0 ≤ CΔ) (hβ : 0 ≤ β)
    (hmargin : S.MarginConditionFor (fun t => S.lookahead W t) π B q₀ C CΔ β) :
    ∫ x, W B x ∂q₀
        - CΔ * ∑ s ∈ Finset.Icc 1 B,
            S.unsolvedMass π B q₀ s * (2 * ε (B - s + 1)) ^ (β + 1)
      ≤ S.SP π B q₀ := by
  /-- Notation: $t=B-s+1$, $H_s:=\{T_{\mathsf G}\ge s\}$,
  $D_s:=\{x:\Delta^W_t(x)\le 2\varepsilon_t\}$ with $\Delta^W_t$ the action gap of $Q^W_t$
  over $\mathcal C_t$, and $E_s:=H_s\cap X_{s-1}^{-1}(D_s)$. The set $E_s$ need not be
  measurable; let $\widetilde E_s\supseteq E_s$ be a measurable set with
  $q_0(\widetilde E_s)=q_0(E_s)$. -/
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set X, ∀ s, E s = {x | (s : ℕ∞) ≤ S.hit π B x} ∩
      S.traj π B (s - 1) ⁻¹' {x | actionGap (S.lookahead W (B - s + 1)) (C (B - s + 1)) x
        ≤ ENNReal.ofReal (2 * ε (B - s + 1))} := ⟨_, fun _ => rfl⟩
  have hεs : ∀ s ∈ Finset.Icc 1 B, 0 ≤ 2 * ε (B - s + 1) := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    have := hε (B - s + 1) (by omega) (by omega)
    linarith
  /-- Step 1: at a visited unsolved state $x=X_{s-1}$, let $a^\circ$ be the candidate action
  given by improvability ($\eta=0$): $W_t(x)\le Q^W_t(x,a^\circ)$. The one-step lemma gives
  $Q^W_t(x,a^\circ)-Q^W_t(x,\pi_t(x))\le 2\varepsilon_t$, and this difference is $\le 0$
  when $\Delta^W_t(x)>2\varepsilon_t$ (no regret above the gap; $Q^W_t\le 1$). Hence
  $W_t(x)-Q^W_t(x,\pi_t(x))\le 2\varepsilon_t\mathbf 1[x_0\in\widetilde E_s]$, and the
  telescoping lemma gives, for $q_0$-almost every $x_0$,
  $W_B(x_0)-V_B^\pi(x_0)\le\sum_{s=1}^B\mathbf 1[x_0\in\widetilde E_s]\,2\varepsilon_t$. -/
  have hae : ∀ᵐ x₀ ∂q₀, W B x₀ - S.Vpi π B x₀ ≤
      ∑ s ∈ Finset.Icc 1 B, (toMeasurable q₀ (E s)).indicator (fun _ => (1 : ℝ)) x₀
        * (2 * ε (B - s + 1)) := by
    unfold Along at h
    filter_upwards [h] with x₀ hx₀
    have hr : ∀ s ∈ Finset.Icc 1 B, 0 ≤ (toMeasurable q₀ (E s)).indicator
        (fun _ => (1 : ℝ)) x₀ * (2 * ε (B - s + 1)) := fun s hs =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (hεs s hs)
    have hstep : ∀ s : ℕ, 1 ≤ s → s ≤ B → (s : ℕ∞) ≤ S.hit π B x₀ →
        W (B - s + 1) (S.traj π B (s - 1) x₀)
          - S.lookahead W (B - s + 1)
              (S.traj π B (s - 1) x₀, π (B - s + 1) (S.traj π B (s - 1) x₀))
          ≤ (toMeasurable q₀ (E s)).indicator (fun _ => (1 : ℝ)) x₀
              * (2 * ε (B - s + 1)) := by
      intro s h1 h2 h3
      obtain ⟨hg, herr, a, haC, ha⟩ := hx₀ s h1 h2 h3
      have ha' : W (B - s + 1) (S.traj π B (s - 1) x₀) ≤
          S.lookahead W (B - s + 1) (S.traj π B (s - 1) x₀, a) + 0 := ha
      by_cases hgap : actionGap (S.lookahead W (B - s + 1)) (C (B - s + 1))
          (S.traj π B (s - 1) x₀) ≤ ENNReal.ofReal (2 * ε (B - s + 1))
      · have hmem : x₀ ∈ toMeasurable q₀ (E s) := by
          refine subset_toMeasurable _ _ ?_
          rw [hE]
          exact ⟨h3, hgap⟩
        rw [Set.indicator_of_mem hmem, one_mul]
        have h4 := (hg.regret_le herr).1 a haC
        linarith
      · have hopt := hg.optimal_of_lt_gap herr
          ⟨1, by rintro _ ⟨b, rfl⟩; exact hW1 _ _⟩ (not_le.mp hgap)
        have h4 := hopt a haC
        have h6 := hr s (Finset.mem_Icc.mpr ⟨h1, h2⟩)
        linarith
    refine (S.value_gap_telescope W (fun t x _ => hW1 t x) hW0 π B
      (fun s => (toMeasurable q₀ (E s)).indicator
        (fun _ => (1 : ℝ)) x₀ * (2 * ε (B - s + 1))) x₀ hstep).trans
      (Finset.sum_le_sum fun s hs => ?_)
    exact mul_le_of_le_one_left (hr s hs)
      (Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one)
  /-- Step 2: integrate with respect to $q_0$:
  $\mathbb E_{q_0}[W_B]-\mathrm{SP}_B^\pi(q_0)\le\sum_{s=1}^Bq_0(E_s)\,2\varepsilon_t$. -/
  have hint : ∫ x, W B x ∂q₀ - ∑ s ∈ Finset.Icc 1 B,
      q₀.real (toMeasurable q₀ (E s)) * (2 * ε (B - s + 1)) ≤ S.SP π B q₀ :=
    S.integral_sub_le_sp_of_ae_le hF hG B q₀ π hπ (W B) hWint
      (fun s => toMeasurable q₀ (E s))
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
    have hm : S.occupancy π B q₀ s
        {x | actionGap (S.lookahead W (B - s + 1)) (C (B - s + 1)) x
          ≤ ENNReal.ofReal (2 * ε (B - s + 1))}
        ≤ ENNReal.ofReal (CΔ * (2 * ε (B - s + 1)) ^ β) := hmargin s hs'.1 hs'.2 _ hu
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

@[blueprint "thm:occupancy-eta"
  (statement := /-- \emph{Occupancy-sensitive bound with $\eta_t$-optimal retention} (the
    remark after Assumption 1 of the paper). In the situation of the occupancy-sensitive
    provability bound, replace candidate retention by: some candidate action $a$ satisfies
    $Q_t^*(x,a')\le Q_t^*(x,a)+\eta_t$ for all $a'\in\mathcal A$. Then
    \[
      \mathrm{SP}_B^{\pi}(q_0)\ \ge\ \mathrm{SP}_B^*(q_0)
      -\sum_{s=1}^B\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)\,
        (2\varepsilon_{B-s+1}+\eta_{B-s+1}).
    \] -/)]
theorem occupancy_bound_approx_retention (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (B : ℕ) (hV : MeasurableSet {x | S.Reach B x})
    (q₀ : Measure X) [IsProbabilityMeasure q₀]
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t))
    (C : ℕ → Set (X × A)) (Qhat : ℕ → X × A → ℝ) (ε η : ℕ → ℝ)
    (h : S.Along π B q₀ fun t x =>
      IsGreedyAt (C t) (Qhat t) x (π t x) ∧
        (∀ a, (x, a) ∈ C t → |Qhat t (x, a) - S.Qstar t (x, a)| ≤ ε t) ∧
        ∃ a, (x, a) ∈ C t ∧ ∀ a', S.Qstar t (x, a') ≤ S.Qstar t (x, a) + η t) :
    S.SPstar B q₀
        - ∑ s ∈ Finset.Icc 1 B,
            S.unsolvedMass π B q₀ s * (2 * ε (B - s + 1) + η (B - s + 1))
      ≤ S.SP π B q₀ := by
  /-- Step 1: $V^*$ is improvable inside $\mathcal C_t$ up to $\eta_t$ on the relevant
  states. Indeed a relevant state $x=X_{s-1}$ is unsolved and $t=B-s+1\ge 1$, so by the
  Bellman recursion $V_t^*(x)=\max(0,\sup_{a'}Q_t^*(x,a'))$; the supremum is at most
  $Q_t^*(x,a)+\eta_t$ by hypothesis, and $0\le Q_t^*(x,a)+\eta_t$ because $Q_t^*\ge 0$ and
  $\eta_t\ge 0$ (take $a'=a$ in the hypothesis). Moreover $Q_t^*=Q^{V^*}_t$ by definition. -/
  have h' : S.Along π B q₀ fun t x =>
      IsGreedyAt (C t) (Qhat t) x (π t x) ∧
        (∀ a, (x, a) ∈ C t → |Qhat t (x, a) - S.lookahead S.Vstar t (x, a)| ≤ ε t) ∧
        S.ImprovableAt S.Vstar (C t) (η t) t x := by
    unfold Along at h ⊢
    filter_upwards [h] with x₀ hx₀ s h1 h2 h3
    obtain ⟨hg, herr, a, haC, ha⟩ := hx₀ s h1 h2 h3
    have hns : S.traj π B (s - 1) x₀ ∉ S.solved :=
      (S.le_hit_iff π B s x₀).mp h3 (s - 1) (by omega)
    have hη : 0 ≤ η (B - s + 1) := by
      have := ha a
      linarith
    have hq := S.qstar_nonneg (B - s + 1) (S.traj π B (s - 1) x₀, a)
    have hA : Nonempty A := ⟨a⟩
    have key : S.Vstar (B - s + 1) (S.traj π B (s - 1) x₀) ≤
        S.Qstar (B - s + 1) (S.traj π B (s - 1) x₀, a) + η (B - s + 1) := by
      rw [S.bellman.2 (B - s + 1) (by omega) (S.traj π B (s - 1) x₀),
        Set.indicator_of_notMem hns]
      exact max_le (by linarith) (ciSup_le fun a' => ha a')
    exact ⟨hg, herr, a, haC, key⟩
  /-- Step 2: apply the bound for a reference value with $W=V^*$, which is integrable,
  at most $1$, and equal to $\mathbf 1_{\mathsf G}$ at horizon $0$. -/
  have hmain := S.value_bound hF hG B q₀ π hπ S.Vstar (S.integrable_vstar B hV q₀)
    (fun t x _ => S.vstar_le_one t x)
    (fun x hx => by rw [S.bellman.1, Set.indicator_of_notMem hx]) C Qhat ε η h'
  exact hmain

end LeanStatProve.VerifierSystem
