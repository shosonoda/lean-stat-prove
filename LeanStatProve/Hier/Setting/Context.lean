import LeanStatProve.Hier.Setting.GoalSystem

/-!
# Exact-match learners on blocks recurring in different contexts (definitions)

The family: a theorem is a list `x = (x_0, …, x_{m-1})` of block types in a finite set `J`;
the block of type `j` is closed exactly by the action `θ j` of a hidden rule table
`θ : J → A` (`tableSystem θ`). Training data are `N` theorems `xs` with the teacher's proofs.

* A *flat exact-match prover* treats every flat state (the whole list of remaining goals) as
  a separate thing to learn: at a state that occurred in the training proofs it knows the
  teacher's action, and at any other state it can only try a list of actions `d s` that
  does not depend on the data (`FlatExactSucc`).
* A *block-local exact-match prover* is the same learner applied to the decomposed
  representation: its state is the block alone (`HierExactSucc`).

Probabilities are with respect to the uniform distribution on finite types (`frac`).

This module contains definitions only.
-/

namespace LeanStatProve.Hier

@[blueprint "def:frac"
  (statement := /-- For a predicate $p$ on a finite type $\alpha$,
    $\mathrm{frac}(p):=|\{a:p(a)\}|/|\alpha|$ is the probability of $p$ under the uniform
    distribution on $\alpha$. -/)]
noncomputable def frac {α : Type*} [Fintype α] (p : α → Prop) : ℝ :=
  (Nat.card {a // p a} : ℝ) / Fintype.card α

variable {J A : Type*}

@[blueprint "def:suffix"
  (statement := /-- The flat state in which block $i$ of the theorem $x=(x_0,\dots,x_{m-1})$
    is attacked: the list $(x_i,\dots,x_{m-1})$ of remaining goals. -/)]
def suffix {m : ℕ} (x : Fin m → J) (i : Fin m) : List J :=
  (List.ofFn x).drop i

@[blueprint "def:flat-exact-succ"
  (statement := /-- An upper bound on the success event of a \emph{flat exact-match prover}
    with default lists $d$. On the test theorem $x$, at each position $i$ the prover is in
    the flat state $s_i=(x_i,\dots,x_{m-1})$. If $s_i$ occurred as a state of some training
    proof, the prover knows the teacher's action. Otherwise the actions it tries form a list
    $d(s_i)$ that depends on the state only, and it succeeds at this position only if
    $\theta(x_i)\in d(s_i)$. Every prover that shares knowledge between states only by exact
    match (every ``occurrence-level'' learner, whatever its training rule) succeeds on $x$
    only if this event holds for its lists $d$. -/)]
def FlatExactSucc {m N : ℕ} (d : List J → Finset A) (θ : J → A) (xs : Fin N → Fin m → J)
    (x : Fin m → J) : Prop :=
  ∀ i : Fin m, (∃ n j, suffix (xs n) j = suffix x i) ∨ θ (x i) ∈ d (suffix x i)

@[blueprint "def:hier-exact-succ"
  (statement := /-- The success event of the \emph{block-local exact-match prover}: every
    block type of the test theorem $x$ occurred in some training theorem. On this event the
    prover that memorizes the teacher's action for each block type it has seen replays a
    complete proof of $x$. -/)]
def HierExactSucc {m N : ℕ} (xs : Fin N → Fin m → J) (x : Fin m → J) : Prop :=
  ∀ i : Fin m, ∃ n j, xs n j = x i

@[blueprint "def:sample-threshold"
  (statement := /-- The explicit sufficient-sample threshold obtained by solving
    $L\,c\,(aN^{-\gamma})^{p}\le\delta/w$ for $N$:
    \[
      \bar N(w;c,a,p,\gamma,L,\delta):=\Bigl(\frac{w\,c\,a^{p}\,L}{\delta}\Bigr)^{1/(p\gamma)} .
    \]
    Here $w$ is the number of shares into which the target failure level $\delta$ is
    divided. -/)]
noncomputable def sampleThreshold (w c a p γ L δ : ℝ) : ℝ :=
  (w * c * a ^ p * L / δ) ^ (1 / (p * γ))

end LeanStatProve.Hier
