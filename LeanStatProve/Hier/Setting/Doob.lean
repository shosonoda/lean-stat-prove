import LeanStatProve.Setting.VerifierSystem
import LeanStatProve.Hier.Setting.Decision

/-!
# Success-conditioned teacher kernels: the Doob transform (definitions)

Definitions of the appendix *Success-Conditioned Teacher Kernels* of the paper. A base
teacher `q0 : X → A → ℝ` (a probability vector `q0 x` on the finite action type `A` at
every state `x`) is rolled out in a verifier system `S`; the rollout stops when it reaches a
solved state.

* `successToGo S q0 r x`: the success-to-go function `h_r(x)`, the probability that the base
  rollout started at `x` reaches the solved set within `r` steps.
* `doobTeacher S q0 r x a`: the Doob-transformed (success-conditioned) teacher
  `q*_r(a | x) = q0(a | x) h_{r-1}(F(x,a)) / h_r(x)`.
* `pathProb S q r x as`: the probability that the stopped rollout of a horizon-indexed kernel
  `q : ℕ → X → A → ℝ`, started at `x` with `r` steps remaining, plays the actions `as` first.
* `IsFirstHit S r x as`: `as` is a complete successful stopped trajectory from `x` with
  horizon `r` (it reaches the solved set for the first time at its end, within `r` steps), and
  `firstHitPaths S r x` is the finite set of these paths.
* `rolloutProb S q0 x as` and `HitsWithin S x as`: the probability of an action sequence under
  the base rollout that is *not* stopped, and the event that it visits the solved set.

This module contains definitions only; the theorems are in `LeanStatProve.Hier.Doob`.

## Conventions

* The horizon index is the number of remaining steps: `q r x` is used at state `x` when `r`
  steps remain. The base teacher is the constant family `fun _ => q0`.
* Membership in the solved set is decided classically.
-/

namespace LeanStatProve.Hier

variable {X A : Type*}

open Classical in
@[blueprint "def:doob-success-to-go"
  (statement := /-- The \emph{success-to-go function} of a base teacher $q^0$ in a verifier
    system $(\mathcal X,\mathcal A,F,\mathsf G)$ with a finite action set: for a remaining
    horizon $r\ge 0$,
    \[
      h_0(x)=\mathbf 1[x\in\mathsf G],\qquad
      h_{r+1}(x)=\mathbf 1[x\in\mathsf G]
        +\mathbf 1[x\notin\mathsf G]\sum_{a\in\mathcal A}q^0(a\mid x)\,h_r(F(x,a)).
    \]
    This is $h_r(x)=\mathbb P_x^{q^0}(\exists t\le r:\ S_t\in\mathsf G)$, the probability
    that the base rollout started at $x$ reaches a solved state within $r$ steps. -/)]
noncomputable def successToGo [Fintype A] (S : VerifierSystem X A) (q0 : X → A → ℝ) :
    ℕ → X → ℝ
  | 0, x => if x ∈ S.solved then 1 else 0
  | r + 1, x =>
    if x ∈ S.solved then 1 else ∑ a, q0 x a * successToGo S q0 r (S.step x a)

@[blueprint "def:doob-success-teacher"
  (statement := /-- The \emph{Doob-transformed teacher}. For $r\ge 1$ and
    $x\notin\mathsf G$ with $h_r(x)>0$,
    \[
      q_r^\star(a\mid x)
      :=\mathbb P^{q^0}(A_0=a\mid S_0=x,\ \exists t\le r:\ S_t\in\mathsf G)
      =\frac{q^0(a\mid x)\,h_{r-1}(F(x,a))}{h_r(x)}.
    \]
    (The formula is used as the definition for all $r$ and $x$; it is meaningful only for
    $r\ge 1$, $x\notin\mathsf G$ and $h_r(x)>0$.) -/)]
noncomputable def doobTeacher [Fintype A] (S : VerifierSystem X A) (q0 : X → A → ℝ) (r : ℕ)
    (x : X) (a : A) : ℝ :=
  q0 x a * successToGo S q0 (r - 1) (S.step x a) / successToGo S q0 r x

open Classical in
@[blueprint "def:path-prob"
  (statement := /-- The \emph{path probability} of a stopped rollout. Let
    $q=(q_r)_{r\ge 0}$ be a kernel indexed by the remaining horizon. The rollout started at
    $x$ with $r$ steps remaining stops when it reaches $\mathsf G$ or when no step remains;
    otherwise it plays $a\sim q_r(\cdot\mid x)$ and continues from $F(x,a)$ with $r-1$ steps
    remaining. $P^q_r(x;a_1\cdots a_k)$ is the probability that it plays $a_1,\dots,a_k$ as
    its first $k$ actions:
    \[
      P^q_r(x;\varepsilon)=1,\qquad P^q_0(x;a\,w)=0,\qquad
      P^q_{r+1}(x;a\,w)=\mathbf 1[x\notin\mathsf G]\;q_{r+1}(a\mid x)\,P^q_r(F(x,a);w).
    \]
    The base teacher $q^0$ is the constant family $q_r=q^0$. -/)]
noncomputable def pathProb (S : VerifierSystem X A) (q : ℕ → X → A → ℝ) :
    ℕ → X → List A → ℝ
  | _, _, [] => 1
  | 0, _, _ :: _ => 0
  | r + 1, x, a :: as =>
    if x ∈ S.solved then 0 else q (r + 1) x a * pathProb S q r (S.step x a) as

@[blueprint "def:first-hit"
  (statement := /-- A sequence of actions $a_1\cdots a_k$ is a \emph{first-hit path} from
    $x$ with horizon $r$ if $k\le r$, the state $F^*(x,a_1\cdots a_k)$ reached at the end is
    solved, and no state $F^*(x,a_1\cdots a_i)$ with $i<k$ reached before is solved. The
    first-hit paths are exactly the complete successful trajectories of a stopped rollout
    with horizon $r$. -/)]
def IsFirstHit (S : VerifierSystem X A) (r : ℕ) (x : X) (as : List A) : Prop :=
  as.length ≤ r ∧ S.run x as ∈ S.solved ∧ ∀ i < as.length, S.run x (as.take i) ∉ S.solved

open Classical in
@[blueprint "def:first-hit-paths"
  (statement := /-- The finite set $\mathcal P_r(x)$ of first-hit paths from $x$ with
    horizon $r$, defined by recursion: $\mathcal P_r(x)=\{\varepsilon\}$ if
    $x\in\mathsf G$; $\mathcal P_0(x)=\emptyset$ if $x\notin\mathsf G$; and
    $\mathcal P_{r+1}(x)=\bigcup_{a\in\mathcal A}\{a\,w: w\in\mathcal P_r(F(x,a))\}$ if
    $x\notin\mathsf G$. (It is proved in \texttt{mem\_firstHitPaths} that
    $w\in\mathcal P_r(x)$ if and only if $w$ is a first-hit path from $x$ with
    horizon $r$.) -/)]
noncomputable def firstHitPaths [Fintype A] [DecidableEq A] (S : VerifierSystem X A) :
    ℕ → X → Finset (List A)
  | 0, x => if x ∈ S.solved then {[]} else ∅
  | r + 1, x =>
    if x ∈ S.solved then {[]}
    else Finset.univ.biUnion fun a => (firstHitPaths S r (S.step x a)).image (List.cons a)

@[blueprint "def:rollout-prob"
  (statement := /-- The probability of an action sequence under the base rollout that is
    \emph{not} stopped at solved states:
    $R(x;\varepsilon)=1$ and $R(x;a\,w)=q^0(a\mid x)\,R(F(x,a);w)$, i.e.\
    $R(x;a_1\cdots a_k)=\prod_{i=1}^{k}q^0(a_i\mid F^*(x,a_1\cdots a_{i-1}))$. -/)]
noncomputable def rolloutProb (S : VerifierSystem X A) (q0 : X → A → ℝ) : X → List A → ℝ
  | _, [] => 1
  | x, a :: as => q0 x a * rolloutProb S q0 (S.step x a) as

@[blueprint "def:hits-within"
  (statement := /-- The trajectory of a sequence of actions $a_1\cdots a_k$ from $x$
    \emph{visits the solved set} if $F^*(x,a_1\cdots a_i)\in\mathsf G$ for some
    $0\le i\le k$. -/)]
def HitsWithin (S : VerifierSystem X A) (x : X) (as : List A) : Prop :=
  ∃ i ≤ as.length, S.run x (as.take i) ∈ S.solved

end LeanStatProve.Hier
