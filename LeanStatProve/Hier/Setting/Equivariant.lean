import LeanStatProve.Hier.Setting.Context

/-!
# Permutation-equivariant flat learners (definitions)

The family is the one of `LeanStatProve.Hier.Setting.Context`: a theorem is a list
`x = (x_0, …, x_{m-1})` of block types in `J`, the block of type `j` is closed exactly by the
action `θ j` of a rule table `θ : J → A`, and the flat state at position `i` is the list
`suffix x i` of remaining goals.

* `IsBalanced θ`: every action is the answer for the same number of block types.
* `FlatBlindSucc`: an upper bound on the success event of a flat prover whose list of actions
  at an unseen state may depend on all the training data but not on the unseen state.
* `IsEquivariant L`: the learner `L` (training data, query state ↦ list of actions) treats
  states as opaque tokens: renaming the states does not change its answers.
* `flatData θ xs`: the state-action pairs of the teacher's proofs of the training theorems.
* `FlatLearnerSucc L θ xs x`: the flat prover that tries the lists of the learner `L` trained
  on `flatData θ xs` proves the test theorem `x`.

This module contains definitions only.
-/

namespace LeanStatProve.Hier

variable {J A : Type*}

@[blueprint "def:balanced-table"
  (statement := /-- A rule table $\theta:\mathcal J\to\mathcal A$ is \emph{balanced} when
    every action is the answer for the same number of block types:
    $|\theta^{-1}(a)|\cdot|\mathcal A|=|\mathcal J|$ for every $a\in\mathcal A$. For nonempty
    $\mathcal J$ this says that $\theta(j)$ is uniform on $\mathcal A$ when $j$ is uniform on
    $\mathcal J$. -/)]
def IsBalanced [Fintype J] [Fintype A] [DecidableEq A] (θ : J → A) : Prop :=
  ∀ a : A, Fintype.card {j // θ j = a} * Fintype.card A = Fintype.card J

@[blueprint "def:flat-blind-succ"
  (statement := /-- An upper bound on the success event of a \emph{state-blind flat prover}
    with lists $d$. On the test theorem $x$, at each position $i$ the prover is in the flat
    state $s_i=(x_i,\dots,x_{m-1})$. If $s_i$ occurred as a state of some training proof, the
    prover may know the teacher's action. Otherwise the actions it tries form a list
    $d(\theta,x^{(1)},\dots,x^{(N)})$ that may depend on everything seen in training (the
    training theorems and the rule table, hence in particular all observed state--action
    pairs) but not on the unseen state $s_i$, and it succeeds at this position only if
    $\theta(x_i)\in d(\theta,x^{(1)},\dots,x^{(N)})$. -/)]
def FlatBlindSucc {m N : ℕ} (d : (J → A) → (Fin N → Fin m → J) → Finset A) (θ : J → A)
    (xs : Fin N → Fin m → J) (x : Fin m → J) : Prop :=
  ∀ i : Fin m, (∃ n j, suffix (xs n) j = suffix x i) ∨ θ (x i) ∈ d θ xs

@[blueprint "def:equivariant-learner"
  (statement := /-- A \emph{learner} on a state space $\mathcal Z$ maps a finite set $D$ of
    state--action pairs (the training data) and a query state $z$ to a list
    $L(D,z)\subseteq\mathcal A$ of actions to try. It is \emph{permutation-equivariant} (it
    treats states as opaque tokens) when renaming the states does not change its answers:
    \[
      L(\sigma D,\sigma z)=L(D,z)\qquad\text{for every permutation }\sigma\text{ of }\mathcal Z,
      \quad \sigma D:=\{(\sigma z',a):(z',a)\in D\}.
    \] -/)]
def IsEquivariant {Z : Type*} (L : Finset (Z × A) → Z → Finset A) : Prop :=
  ∀ (σ : Equiv.Perm Z) (D : Finset (Z × A)) (z : Z),
    L (D.map (Equiv.prodCongr σ (Equiv.refl A)).toEmbedding) (σ z) = L D z

@[blueprint "def:flat-data"
  (statement := /-- The training data of a flat learner: the set of the state--action pairs
    $\bigl((x^{(n)}_j,\dots,x^{(n)}_{m-1}),\ \theta(x^{(n)}_j)\bigr)$, $n<N$, $j<m$, of the
    teacher's proofs of the training theorems $x^{(1)},\dots,x^{(N)}$. -/)]
def flatData [DecidableEq J] [DecidableEq A] {m N : ℕ} (θ : J → A)
    (xs : Fin N → Fin m → J) : Finset (List J × A) :=
  Finset.univ.image fun q : Fin N × Fin m => (suffix (xs q.1) q.2, θ (xs q.1 q.2))

@[blueprint "def:flat-learner-succ"
  (statement := /-- The success event of the \emph{flat prover of a learner} $L$ on flat
    states: trained on the state--action pairs $D$ of the teacher's proofs of the training
    theorems, it tries at the state $s$ the actions of the list $L(D,s)$. It proves the test
    theorem $x$ if and only if $\theta(x_i)\in L(D,(x_i,\dots,x_{m-1}))$ for every position
    $i$. -/)]
def FlatLearnerSucc [DecidableEq J] [DecidableEq A] {m N : ℕ}
    (L : Finset (List J × A) → List J → Finset A) (θ : J → A) (xs : Fin N → Fin m → J)
    (x : Fin m → J) : Prop :=
  ∀ i : Fin m, θ (x i) ∈ L (flatData θ xs) (suffix x i)

end LeanStatProve.Hier
