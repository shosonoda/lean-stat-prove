import LeanStatProve.Setting.Learning

/-!
# Extensions beyond the paper (definitions)

Definitions used by the results that go beyond the paper:

* `lookahead`, `ImprovableAt`, `MarginConditionFor`: the regret analysis for an arbitrary
  reference value `W_t` instead of the optimal value `V_t^*`;
* `Qrand`, `SPrand`: the action value and the statistical provability of a randomized
  Markov rollout (behaviour) policy `μ`;
* `DepthModel.epsNoiseless`: the value-estimation error without the rollout-noise term.

This module contains definitions only.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LeanStatProve

namespace VerifierSystem

variable {X A : Type*} (S : VerifierSystem X A)

@[blueprint "def:lookahead"
  (statement := /-- The \emph{one-step lookahead score} of a reference value
    $(W_t)_t$: $Q^W_t(x,a):=W_{t-1}(F(x,a))$. For $W=V^*$ this is $Q_t^*$. -/)]
def lookahead (W : ℕ → X → ℝ) (t : ℕ) (z : X × A) : ℝ :=
  W (t - 1) (S.step z.1 z.2)

@[blueprint "def:improvable"
  (statement := /-- \emph{Candidate improvability} of a reference value $W$ at $x$ and
    remaining horizon $t$, up to a slack $\eta$: some candidate action $a$,
    $(x,a)\in\mathcal C$, satisfies $W_t(x)\le W_{t-1}(F(x,a))+\eta$. For $W=V^*$ and
    $\eta=0$ this is implied by candidate retention; for the value $V^\mu$ of a rollout
    policy it holds when $\mu_t(\cdot\mid x)$ is concentrated on the candidate actions. -/)]
def ImprovableAt (W : ℕ → X → ℝ) (C : Set (X × A)) (η : ℝ) (t : ℕ) (x : X) : Prop :=
  ∃ a, (x, a) ∈ C ∧ W t x ≤ W (t - 1) (S.step x a) + η

variable [MeasurableSpace X]

@[blueprint "def:margin-for"
  (statement := /-- The margin condition for a general score $(Q_t)_t$:
    $O_s^{\pi}(\Delta^Q_t\le u)\le C_\Delta u^\beta$ for $s=1,\dots,B$, $u\ge 0$,
    $t=B-s+1$, where $\Delta^Q_t$ is the action gap of $Q_t$ over $\mathcal C_t$. -/)]
def MarginConditionFor (Q : ℕ → X × A → ℝ) (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X)
    (C : ℕ → Set (X × A)) (CΔ β : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ B → ∀ u : ℝ, 0 ≤ u →
    S.occupancy π B q₀ s
        {x | actionGap (Q (B - s + 1)) (C (B - s + 1)) x ≤ ENNReal.ofReal u}
      ≤ ENNReal.ofReal (CΔ * u ^ β)

variable [MeasurableSpace A]

@[blueprint "def:Qrand"
  (statement := /-- The action value of a randomized Markov rollout policy $\mu$:
    $Q^\mu_t(x,a):=V^\mu_{t-1}(F(x,a))$, the probability that playing $a$ and then rolling
    out $\mu$ for the remaining $t-1$ verifier calls reaches a verified proof. -/)]
noncomputable def Qrand (μ : ℕ → Kernel X A) (t : ℕ) (z : X × A) : ℝ :=
  S.lookahead (S.Vrand μ) t z

@[blueprint "def:SPrand"
  (statement := /-- Statistical provability of a randomized Markov policy $\mu$:
    $\mathrm{SP}_B^\mu(q_0):=\mathbb E_{q_0}[V_B^\mu(X)]$. -/)]
noncomputable def SPrand (μ : ℕ → Kernel X A) (B : ℕ) (q₀ : Measure X) : ℝ :=
  ∫ x, S.Vrand μ B x ∂q₀

end VerifierSystem

@[blueprint "def:eps-noiseless"
  (statement := /-- The value-estimation error of a depth model without the rollout-noise
    term:
    $\varepsilon^{\circ}:=\varepsilon_{\mathrm{app}}
      +C_{\mathrm{cov}}(L_H+L_Q)\,c^{-1/d}\bigl(\log(2N/\delta)/N\bigr)^{1/d}+\xi$. -/)]
noncomputable def DepthModel.epsNoiseless {Z : Type*} [MeasurableSpace Z] (M : DepthModel Z)
    (Q : Z → ℝ) : ℝ :=
  epsApp M.H Q M.C + (M.LH + M.LQ) * covRadius M.c M.d M.N (2 * M.δ) + M.ξ

end LeanStatProve
