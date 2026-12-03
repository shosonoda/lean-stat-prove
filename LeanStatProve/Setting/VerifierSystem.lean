import Mathlib
import Architect

/-!
# Verifier systems and statistical provability (definitions)

Definitions of Section 2 of the paper (*Proof Search as a Reachability MDP*):
the verifier interface `(X, A, F, G)`, budgeted provability `Reach`, the optimal value
`Vstar`, the one-step action value `Qstar`, deterministic policies and their trajectories,
the hitting time of the solved set, the value `Vpi` of a policy, statistical provability
`SP` / `SPstar`, the average truncated proof length `Len`, the induced transition kernel,
randomized Markov policies, faithful encodings and the shortest proof length.

This module contains definitions only; the theorems are in `LeanStatProve.MDP.*`.

## Conventions

* A policy is indexed by the *remaining horizon*: `π t x` is the action played at state `x`
  when `t` verifier calls remain. A run with budget `B` plays `π (B - s)` at elapsed step `s`.
* Values are real numbers in `[0, 1]`; because the verifier is deterministic and the policies
  considered here are deterministic, they are indicators.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LeanStatProve

@[blueprint "def:verifier-system"
  (statement := /-- A \emph{verifier system} (proof-search system) consists of a state space
    $\mathcal X$ of proof states, an action space $\mathcal A$ of prover moves, a deterministic
    verifier update $F:\mathcal X\times\mathcal A\to\mathcal X$ (invalid actions are mapped to
    explicit failure states) and a solved set $\mathsf G\subseteq\mathcal X$. -/)]
structure VerifierSystem (X A : Type*) where
  /-- The deterministic verifier update `F`. -/
  step : X → A → X
  /-- The solved set `G`. -/
  solved : Set X

namespace VerifierSystem

variable {X A : Type*}

@[blueprint "def:prov"
  (statement := /-- \emph{Budgeted provability}. $\mathrm{Prov}_t(x)$ holds when a solved state
    can be reached from $x$ within at most $t$ verifier calls:
    $\mathrm{Prov}_0(x)\iff x\in\mathsf G$ and
    $\mathrm{Prov}_{t+1}(x)\iff x\in\mathsf G\ \lor\ \exists a,\ \mathrm{Prov}_t(F(x,a))$. -/)]
def Reach (S : VerifierSystem X A) : ℕ → X → Prop
  | 0, x => x ∈ S.solved
  | t + 1, x => x ∈ S.solved ∨ ∃ a, S.Reach t (S.step x a)

@[blueprint "def:run"
  (statement := /-- The state $F(\cdots F(F(x,a_1),a_2)\cdots,a_k)$ reached from $x$ by
    executing a finite sequence of actions $a_1,\dots,a_k$. -/)]
def run (S : VerifierSystem X A) (x : X) (as : List A) : X :=
  as.foldl S.step x

@[blueprint "def:Vstar"
  (statement := /-- The optimal budgeted success probability
    $V_t^*(x):=\mathbf 1[\mathrm{Prov}_t(x)]$. It is proved in
    \texttt{vstar\_eq\_iSup\_vpi} that $V_t^*(x)=\sup_\pi V_t^\pi(x)$, which is the definition
    used in the paper. -/)]
noncomputable def Vstar (S : VerifierSystem X A) (t : ℕ) : X → ℝ :=
  {x | S.Reach t x}.indicator fun _ => 1

@[blueprint "def:Qstar"
  (statement := /-- The optimal one-step action value at remaining horizon $t\ge 1$:
    $Q_t^*(x,a):=V_{t-1}^*(F(x,a))$. -/)]
noncomputable def Qstar (S : VerifierSystem X A) (t : ℕ) (z : X × A) : ℝ :=
  S.Vstar (t - 1) (S.step z.1 z.2)

@[blueprint "def:traj"
  (statement := /-- The trajectory of a deterministic policy $\pi=(\pi_t)_t$ (indexed by the
    remaining horizon) run with budget $B$ from $X_0=x$:
    $X_{s+1}=F(X_s,\pi_{B-s}(X_s))$. -/)]
def traj (S : VerifierSystem X A) (π : ℕ → X → A) (B : ℕ) : ℕ → X → X
  | 0, x => x
  | s + 1, x => S.step (S.traj π B s x) (π (B - s) (S.traj π B s x))

@[blueprint "def:hit"
  (statement := /-- The hitting time of the solved set,
    $T_{\mathsf G}:=\inf\{s\ge 0: X_s\in\mathsf G\}\in\mathbb N\cup\{\infty\}$, as a function
    of the initial state. -/)]
noncomputable def hit (S : VerifierSystem X A) (π : ℕ → X → A) (B : ℕ) (x : X) : ℕ∞ :=
  ⨅ (s : ℕ) (_ : S.traj π B s x ∈ S.solved), (s : ℕ∞)

@[blueprint "def:Vpi"
  (statement := /-- The budgeted success probability of a deterministic policy,
    $V_B^\pi(x):=\mathbb P_x^\pi(T_{\mathsf G}\le B)=\mathbf 1[T_{\mathsf G}(x)\le B]$. -/)]
noncomputable def Vpi (S : VerifierSystem X A) (π : ℕ → X → A) (B : ℕ) : X → ℝ :=
  {x | S.hit π B x ≤ (B : ℕ∞)}.indicator fun _ => 1

variable [MeasurableSpace X]

@[blueprint "def:SP"
  (statement := /-- \emph{Statistical provability} of a policy $\pi$ under the initial-state
    distribution $q_0$ with budget $B$:
    $\mathrm{SP}_B^\pi(q_0):=\mathbb E_{q_0}[V_B^\pi(X)]$. -/)]
noncomputable def SP (S : VerifierSystem X A) (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X) : ℝ :=
  ∫ x, S.Vpi π B x ∂q₀

@[blueprint "def:SPstar"
  (statement := /-- Optimal statistical provability:
    $\mathrm{SP}_B^*(q_0):=\mathbb E_{q_0}[V_B^*(X)]$. -/)]
noncomputable def SPstar (S : VerifierSystem X A) (B : ℕ) (q₀ : Measure X) : ℝ :=
  ∫ x, S.Vstar B x ∂q₀

@[blueprint "def:unsolved-mass"
  (statement := /-- The \emph{unsolved-mass curve} of a policy:
    $s\mapsto\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)$. -/)]
noncomputable def unsolvedMass (S : VerifierSystem X A) (π : ℕ → X → A) (B : ℕ)
    (q₀ : Measure X) (s : ℕ) : ℝ :=
  q₀.real {x | (s : ℕ∞) ≤ S.hit π B x}

@[blueprint "def:Len"
  (statement := /-- The \emph{average truncated proof length}
    $\mathrm{Len}_B^\pi(q_0):=\mathbb E_{q_0}^{\pi}[T_{\mathsf G}\wedge B]$. -/)]
noncomputable def Len (S : VerifierSystem X A) (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X) :
    ℝ :=
  ∫ x, ((min (S.hit π B x) (B : ℕ∞)).toNat : ℝ) ∂q₀

@[blueprint "def:kernel"
  (statement := /-- The transition kernel induced by the verifier update,
    $P(\cdot\mid x,a):=\delta_{F(x,a)}$. -/)]
noncomputable def kernel [MeasurableSpace A] (S : VerifierSystem X A)
    (hF : Measurable fun z : X × A => S.step z.1 z.2) : Kernel (X × A) X :=
  Kernel.deterministic (fun z : X × A => S.step z.1 z.2) hF

@[blueprint "def:Vrand"
  (statement := /-- Policy evaluation for a \emph{randomized} Markov policy
    $\pi_t(\mathrm{d}a\mid x)$ in the induced MDP:
    $V_0^\pi(x)=\mathbf 1[x\in\mathsf G]$ and
    $V_{t+1}^\pi(x)=\mathbf 1[x\in\mathsf G]\vee
      \int V_t^\pi(F(x,a))\,\pi_{t+1}(\mathrm{d}a\mid x)$. -/)]
noncomputable def Vrand [MeasurableSpace A] (S : VerifierSystem X A) (π : ℕ → Kernel X A) :
    ℕ → X → ℝ
  | 0, x => S.solved.indicator (fun _ => 1) x
  | t + 1, x => max (S.solved.indicator (fun _ => 1) x)
      (∫ a, S.Vrand π t (S.step x a) ∂(π (t + 1) x))

omit [MeasurableSpace X] in
@[blueprint "def:Lstar"
  (statement := /-- The shortest proof length $L^*(x)$: the least horizon $t$ with
    $V_t^*(x)=1$, and $L^*(x)=\infty$ if no such horizon exists. -/)]
noncomputable def Lstar (S : VerifierSystem X A) (x : X) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : S.Reach t x), (t : ℕ∞)

end VerifierSystem

@[blueprint "def:faithful"
  (statement := /-- An encoding $e:\mathcal R\to\mathcal X$ of a lower-level verifier system
    $(\mathcal R,\mathcal A,F_{\mathcal R},\mathsf G_{\mathcal R})$ into
    $(\mathcal X,\mathcal A,F,\mathsf G)$ is \emph{faithful} if
    $e(F_{\mathcal R}(r,a))=F(e(r),a)$ for all $(r,a)$ and
    $r\in\mathsf G_{\mathcal R}\iff e(r)\in\mathsf G$. -/)]
structure FaithfulEncoding {R X A : Type*} (SR : VerifierSystem R A) (S : VerifierSystem X A)
    (e : R → X) : Prop where
  /-- The encoding commutes with the verifier updates. -/
  step_comm : ∀ r a, e (SR.step r a) = S.step (e r) a
  /-- Solved states are preserved and reflected. -/
  solved_iff : ∀ r, r ∈ SR.solved ↔ e r ∈ S.solved

end LeanStatProve
