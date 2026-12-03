import LeanStatProve.MDP.Bellman

/-!
# Verifier interfaces induce deterministic MDPs (`prop:det-mdp`)

The verifier update induces the Markov kernel `P(· | x, a) = δ_{F(x,a)}`. Policy evaluation
in this MDP for a deterministic policy gives `V^π`, and no randomized Markov policy does
better than `V^*`.
-/

open MeasureTheory ProbabilityTheory Set

namespace LeanStatProve.VerifierSystem

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] (S : VerifierSystem X A)

@[blueprint "prop:det-mdp"
  (statement := /-- \emph{Verifier interfaces induce deterministic MDPs.} Any proof-search
    system $(\mathcal X,\mathcal A,F,\mathsf G)$ with measurable $F$ induces a deterministic
    finite-horizon reachability MDP: $P(\cdot\mid x,a)=\delta_{F(x,a)}$ is a Markov kernel. -/)]
theorem det_mdp (hF : Measurable fun z : X × A => S.step z.1 z.2) :
    IsMarkovKernel (S.kernel hF) ∧
      ∀ x a, S.kernel hF (x, a) = Measure.dirac (S.step x a) := by
  constructor
  · /-- The deterministic kernel associated with a measurable map is a Markov kernel. -/
    unfold VerifierSystem.kernel
    infer_instance
  · intro x a
    /-- Evaluating the deterministic kernel gives the Dirac measure at the next state. -/
    simp only [VerifierSystem.kernel, Kernel.deterministic_apply]

@[blueprint "lem:vrand-det"
  (statement := /-- Policy evaluation in the induced MDP for a deterministic (measurable)
    policy $\pi$, viewed as the Dirac kernel $\delta_{\pi_t(x)}$, coincides with
    $V_t^\pi=\mathbb P^\pi_x(T_{\mathsf G}\le t)$. -/)]
theorem vrand_deterministic [MeasurableSingletonClass A] (π : ℕ → X → A)
    (hπ : ∀ t, Measurable (π t)) (t : ℕ) (x : X) :
    S.Vrand (fun t => Kernel.deterministic (π t) (hπ t)) t x = S.Vpi π t x := by
  induction t generalizing x with
  | zero =>
      /-- At horizon zero, both values are the indicator of the solved set. -/
      exact ((S.vpi_rec π).1 x).symm
  | succ t ih =>
      /-- At successor horizon, the Dirac integral selects the action played by the policy,
      and the induction hypothesis identifies the remaining value. -/
      rw [(S.vpi_rec π).2 t x]
      simp only [Vrand, Kernel.deterministic_apply, integral_dirac, ih]

@[blueprint "lem:vrand-le-vstar"
  (statement := /-- No randomized Markov policy beats the optimal value:
    $V_t^\pi(x)\le V_t^*(x)$ for every family of Markov kernels $\pi_t(\mathrm{d}a\mid x)$.
    Hence $V_t^*$ is also the supremum over randomized Markov policies. -/)]
theorem vrand_le_vstar (π : ℕ → Kernel X A) [∀ t, IsMarkovKernel (π t)] (t : ℕ) (x : X) :
    S.Vrand π t x ≤ S.Vstar t x := by
  /-- First show that every randomized value lies in $[0,1]$. If the integrand is not
  integrable, its Bochner integral is zero; otherwise compare it with the constant one. -/
  have hbound : ∀ (s : ℕ) (y : X), 0 ≤ S.Vrand π s y ∧ S.Vrand π s y ≤ 1 := by
    intro s
    induction s with
    | zero =>
        intro y
        by_cases hy : y ∈ S.solved <;>
          simp [VerifierSystem.Vrand, Set.indicator, hy]
    | succ s ih =>
        intro y
        have hint : (∫ a, S.Vrand π s (S.step y a) ∂(π (s + 1) y)) ≤ 1 := by
          by_cases hi : Integrable (fun a => S.Vrand π s (S.step y a)) (π (s + 1) y)
          · calc
              (∫ a, S.Vrand π s (S.step y a) ∂(π (s + 1) y))
                  ≤ ∫ _, (1 : ℝ) ∂(π (s + 1) y) :=
                integral_mono hi (integrable_const _) (fun a => (ih (S.step y a)).2)
              _ = 1 := by simp
          · rw [integral_undef hi]
            exact zero_le_one
        have hind : 0 ≤ S.solved.indicator (fun _ => (1 : ℝ)) y ∧
            S.solved.indicator (fun _ => (1 : ℝ)) y ≤ 1 := by
          by_cases hy : y ∈ S.solved <;> simp [Set.indicator, hy]
        simp only [VerifierSystem.Vrand]
        exact ⟨hind.1.trans (le_max_left _ _), max_le hind.2 hint⟩
  /-- Now induct on the horizon. At a provable state the optimal value is one; otherwise the
  state is unsolved and the induction hypothesis forces the integrand to vanish. -/
  induction t generalizing x with
  | zero =>
      simp [VerifierSystem.Vrand, VerifierSystem.Vstar, VerifierSystem.Reach]
  | succ t ih =>
      by_cases hr : S.Reach (t + 1) x
      · rw [S.vstar_of_reach hr]
        exact (hbound (t + 1) x).2
      · have hx : x ∉ S.solved := fun hx =>
          hr ((S.reach_succ t x).2 (Or.inl hx))
        have ha : ∀ a, ¬ S.Reach t (S.step x a) := by
          intro a h
          exact hr ((S.reach_succ t x).2 (Or.inr ⟨a, h⟩))
        have hzero : ∀ a, S.Vrand π t (S.step x a) = 0 := by
          intro a
          have hle := ih (S.step x a)
          rw [S.vstar_of_not_reach (ha a)] at hle
          exact le_antisymm hle ((hbound t (S.step x a)).1)
        rw [S.vstar_of_not_reach hr]
        simp [VerifierSystem.Vrand, Set.indicator, hx, hzero]

end LeanStatProve.VerifierSystem
