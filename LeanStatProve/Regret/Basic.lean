import LeanStatProve.MDP.Measurability

/-!
# Helper lemmas for the regret analysis

* `regret_telescope`: the pointwise telescoping of `V_B^* - V_B^π` along a trajectory, stopped
  at the hitting time of the solved set, for arbitrary one-step regret bounds;
* `sp_ge_of_ae_le`: integration of a pointwise bound by indicators of measurable events.
-/

open MeasureTheory Set

namespace LeanStatProve.VerifierSystem

variable {X A : Type*} (S : VerifierSystem X A)

@[blueprint "lem:regret-telescope"
  (statement := /-- \emph{Telescoping with general one-step bounds.} Fix an initial state
    $x_0$ and numbers $r_1,\dots,r_B$. Suppose that at every state $X_{s-1}$ visited before
    solution ($T_{\mathsf G}\ge s$, $1\le s\le B$), with $t=B-s+1$, the one-step regret of the
    policy is at most $r_s$:
    $Q_t^*(X_{s-1},a)-Q_t^*(X_{s-1},\pi_t(X_{s-1}))\le r_s$ for every action $a$. Then
    \[
      V_B^*(x_0)-V_B^{\pi}(x_0)\le\sum_{s=1}^B\mathbf 1[T_{\mathsf G}(x_0)\ge s]\,r_s .
    \] -/)]
theorem regret_telescope (π : ℕ → X → A) (B : ℕ) (r : ℕ → ℝ) (x₀ : X)
    (h : ∀ s : ℕ, 1 ≤ s → s ≤ B → (s : ℕ∞) ≤ S.hit π B x₀ → ∀ a,
      S.Qstar (B - s + 1) (S.traj π B (s - 1) x₀, a)
        - S.Qstar (B - s + 1)
            (S.traj π B (s - 1) x₀, π (B - s + 1) (S.traj π B (s - 1) x₀))
        ≤ r s) :
    S.Vstar B x₀ - S.Vpi π B x₀ ≤
      ∑ s ∈ Finset.Icc 1 B,
        {x | (s : ℕ∞) ≤ S.hit π B x}.indicator (fun _ => (1 : ℝ)) x₀ * r s := by
  /-- We prove, by induction on the remaining horizon $n=B-s$, that if
  $T_{\mathsf G}(x_0)\ge s$ then
  $V_n^*(X_s)-V_n^\pi(X_s)\le\sum_{k=s+1}^B\mathbf 1[T_{\mathsf G}(x_0)\ge k]\,r_k$;
  the claim is the case $s=0$. -/
  have key : ∀ n s : ℕ, s + n = B → (s : ℕ∞) ≤ S.hit π B x₀ →
      S.Vstar n (S.traj π B s x₀) - S.Vpi π n (S.traj π B s x₀) ≤
        ∑ k ∈ Finset.Icc (s + 1) B,
          {x | (k : ℕ∞) ≤ S.hit π B x}.indicator (fun _ => (1 : ℝ)) x₀ * r k := by
    intro n
    induction n with
    | zero =>
      /-- For $n=0$ both values equal $\mathbf 1[X_B\in\mathsf G]$ and the sum is empty. -/
      intro s hs _
      have hempty : Finset.Icc (s + 1) B = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, S.bellman.1, (S.vpi_rec π).1, sub_self]
    | succ n ih =>
      intro s hs hhit
      have hsB : s + 1 ≤ B := by omega
      have hBs : B - s = n + 1 := by omega
      have hnext : S.traj π B (s + 1) x₀ =
          S.step (S.traj π B s x₀) (π (n + 1) (S.traj π B s x₀)) := by
        rw [← hBs]; rfl
      by_cases hG : S.traj π B s x₀ ∈ S.solved
      · /-- If $X_s\in\mathsf G$, then $V_{n+1}^\pi(X_s)=1\ge V_{n+1}^*(X_s)$ and
        $T_{\mathsf G}(x_0)\le s$, so that every indicator in the sum vanishes. -/
        have h1 : S.Vstar (n + 1) (S.traj π B s x₀) ≤ 1 := S.vstar_le_one _ _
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
      · /-- If $X_s\notin\mathsf G$, then $T_{\mathsf G}(x_0)\ge s+1$. By the Bellman
        recursion and the one-step bound,
        $V_{n+1}^*(X_s)=\sup_aQ_{n+1}^*(X_s,a)\le Q_{n+1}^*(X_s,\pi_{n+1}(X_s))+r_{s+1}
        =V_n^*(X_{s+1})+r_{s+1}$, while $V_{n+1}^\pi(X_s)\ge V_n^\pi(X_{s+1})$ by policy
        evaluation; conclude by the induction hypothesis at $s+1$. -/
        have hhit' : ((s + 1 : ℕ) : ℕ∞) ≤ S.hit π B x₀ := by
          refine (S.le_hit_iff π B (s + 1) x₀).mpr fun k hk => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
          · exact (S.le_hit_iff π B s x₀).mp hhit k hk'
          · exact hG
        have hidx : B - (s + 1) + 1 = n + 1 := by omega
        have hstep : ∀ a, S.Qstar (n + 1) (S.traj π B s x₀, a)
            - S.Qstar (n + 1) (S.traj π B s x₀, π (n + 1) (S.traj π B s x₀))
            ≤ r (s + 1) := by
          have h' := h (s + 1) (by omega) hsB hhit'
          rw [hidx, Nat.add_sub_cancel] at h'
          exact h'
        have hr : 0 ≤ r (s + 1) := by
          have := hstep (π (n + 1) (S.traj π B s x₀))
          linarith
        have hV : S.Vstar (n + 1) (S.traj π B s x₀) ≤
            S.Qstar (n + 1) (S.traj π B s x₀, π (n + 1) (S.traj π B s x₀)) + r (s + 1) := by
          rw [S.bellman.2 (n + 1) (by omega) (S.traj π B s x₀), Set.indicator_of_notMem hG]
          have : Nonempty A := ⟨π 0 x₀⟩
          refine max_le ?_ (ciSup_le fun a => ?_)
          · have := S.qstar_nonneg (n + 1)
              (S.traj π B s x₀, π (n + 1) (S.traj π B s x₀))
            linarith
          · have := hstep a
            linarith
        have hQ : S.Qstar (n + 1) (S.traj π B s x₀, π (n + 1) (S.traj π B s x₀)) =
            S.Vstar n (S.traj π B (s + 1) x₀) := by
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

section Integration

variable [MeasurableSpace X] [MeasurableSpace A]

omit [MeasurableSpace A] in
@[blueprint "lem:integrable-vstar"
  (statement := /-- If the set $\{\mathrm{Prov}_B\}$ of provable states is measurable, $V_B^*$
    is integrable with respect to every finite measure. -/)]
theorem integrable_vstar (B : ℕ) (hV : MeasurableSet {x | S.Reach B x}) (q₀ : Measure X)
    [IsFiniteMeasure q₀] : Integrable (S.Vstar B) q₀ :=
  (integrable_const (1 : ℝ)).indicator hV

@[blueprint "lem:integrable-vpi"
  (statement := /-- If $F$, $\mathsf G$ and the policy are measurable, $V_B^\pi$ is integrable
    with respect to every finite measure. -/)]
theorem integrable_vpi (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t)) (B : ℕ)
    (q₀ : Measure X) [IsFiniteMeasure q₀] : Integrable (S.Vpi π B) q₀ :=
  (integrable_const (1 : ℝ)).indicator (S.measurableSet_le_hit hF hG π hπ B B).2

@[blueprint "lem:sp-ge-of-ae-le"
  (statement := /-- \emph{Integration of a pointwise regret bound.} Let $M_1,\dots,M_B$ be
    measurable sets and $c_1,\dots,c_B$ real numbers. If
    $V_B^*(x_0)-V_B^\pi(x_0)\le\sum_{s=1}^B\mathbf 1[x_0\in M_s]\,c_s$ for $q_0$-almost every
    $x_0$, then
    $\mathrm{SP}_B^\pi(q_0)\ge\mathrm{SP}_B^*(q_0)-\sum_{s=1}^Bq_0(M_s)\,c_s$. -/)]
theorem sp_ge_of_ae_le (hF : Measurable fun z : X × A => S.step z.1 z.2)
    (hG : MeasurableSet S.solved) (B : ℕ) (hV : MeasurableSet {x | S.Reach B x})
    (q₀ : Measure X) [IsFiniteMeasure q₀]
    (π : ℕ → X → A) (hπ : ∀ t, Measurable (π t))
    (M : ℕ → Set X) (hM : ∀ s, MeasurableSet (M s)) (c : ℕ → ℝ)
    (h : ∀ᵐ x₀ ∂q₀, S.Vstar B x₀ - S.Vpi π B x₀ ≤
      ∑ s ∈ Finset.Icc 1 B, (M s).indicator (fun _ => (1 : ℝ)) x₀ * c s) :
    S.SPstar B q₀ - ∑ s ∈ Finset.Icc 1 B, q₀.real (M s) * c s ≤ S.SP π B q₀ := by
  /-- Both $V_B^*$ and $V_B^\pi$ are bounded and measurable, hence integrable, and
  $\mathrm{SP}_B^*(q_0)-\mathrm{SP}_B^\pi(q_0)=\int(V_B^*-V_B^\pi)\,\mathrm dq_0$. -/
  have hiV : Integrable (S.Vstar B) q₀ := S.integrable_vstar B hV q₀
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
  have hle : ∫ x, (S.Vstar B x - S.Vpi π B x) ∂q₀ ≤
      ∫ x, ∑ s ∈ Finset.Icc 1 B, (M s).indicator (fun _ => (1 : ℝ)) x * c s ∂q₀ :=
    integral_mono_ae (hiV.sub hiP) (integrable_finsetSum _ hterm) h
  rw [integral_sub hiV hiP, hsum] at hle
  unfold SPstar SP
  linarith

end Integration

end LeanStatProve.VerifierSystem
