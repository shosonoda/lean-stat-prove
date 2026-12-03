import LeanStatProve.Hier.Setting.Equivariant

/-!
# Learners on a representation of the flat state (definitions)

The family is the one of `LeanStatProve.Hier.Setting.Context`: a theorem is a list
`x = (x_0, …, x_{m-1})` of block types in `J`, the block of type `j` is closed exactly by the
action `θ j` of a rule table `θ : J → A`, and the flat state at position `i` is the list
`suffix x i` of remaining goals.

A *representation* is a map `φ : List J → R` of flat states. A learner *on the
representation* sees the training pairs and the query state through `φ` only.

* `repData φ θ xs`: the pairs (representation of the state, teacher's action) of the
  teacher's proofs of the training theorems.
* `RepLearnerSucc φ L θ xs x`: the prover that tries the lists of the learner `L` (trained
  on `repData φ θ xs`, queried at `φ s`) proves the test theorem `x`.
* `RepSeen φ xs x`: the representation of every state of the proof of `x` occurred in
  training.
* `recorded`, `memLearner`: the memorizing learner.
* `window c`: the first `c` goals of the state. `posWindow c`: the first `c` goals together
  with the number of remaining goals (the position in the proof).

For `φ = id` these are `flatData` and `FlatLearnerSucc`; `window 1` is the block-local
state, and `window c` with `c ≥ m` is the flat state.

This module contains definitions only.
-/

namespace LeanStatProve.Hier

variable {J A R : Type*}

@[blueprint "def:rep-data"
  (statement := /-- A \emph{representation} of the flat states is a map
    $\varphi:\mathcal J^{\le m}\to\mathcal R$. The training data of a learner on the
    representation $\varphi$ is the set of the pairs
    $\bigl(\varphi(x^{(n)}_j,\dots,x^{(n)}_{m-1}),\ \theta(x^{(n)}_j)\bigr)$, $n<N$, $j<m$:
    the state--action pairs of the teacher's proofs of the training theorems, with every
    state replaced by its representation. -/)]
def repData [DecidableEq R] [DecidableEq A] {m N : ℕ} (φ : List J → R) (θ : J → A)
    (xs : Fin N → Fin m → J) : Finset (R × A) :=
  Finset.univ.image fun q : Fin N × Fin m => (φ (suffix (xs q.1) q.2), θ (xs q.1 q.2))

@[blueprint "def:rep-learner-succ"
  (statement := /-- The success event of the \emph{prover of a learner $L$ on the
    representation $\varphi$}: trained on the represented data $D_\varphi$ of the training
    theorems, it tries at the flat state $s$ the actions of the list
    $L(D_\varphi,\varphi(s))$. It proves the test theorem $x$ if and only if
    $\theta(x_i)\in L(D_\varphi,\varphi(x_i,\dots,x_{m-1}))$ for every position $i$. For
    $\varphi=\mathrm{id}$ this is the flat prover of $L$. -/)]
def RepLearnerSucc [DecidableEq R] [DecidableEq A] {m N : ℕ} (φ : List J → R)
    (L : Finset (R × A) → R → Finset A) (θ : J → A) (xs : Fin N → Fin m → J)
    (x : Fin m → J) : Prop :=
  ∀ i : Fin m, θ (x i) ∈ L (repData φ θ xs) (φ (suffix x i))

@[blueprint "def:rep-seen"
  (statement := /-- The event that, under the representation $\varphi$, every state of the
    proof of the test theorem $x$ occurred in training: for every position $i$ there are a
    training theorem $x^{(n)}$ and a position $j$ with
    $\varphi(x^{(n)}_j,\dots,x^{(n)}_{m-1})=\varphi(x_i,\dots,x_{m-1})$. -/)]
def RepSeen {m N : ℕ} (φ : List J → R) (xs : Fin N → Fin m → J) (x : Fin m → J) : Prop :=
  ∀ i : Fin m, ∃ n j, φ (suffix (xs n) j) = φ (suffix x i)

@[blueprint "def:recorded"
  (statement := /-- For a finite set $D$ of pairs (representation, action) and a value $r$ of
    the representation, $\mathrm{rec}(D,r):=\{a:(r,a)\in D\}$ is the set of the actions
    recorded at $r$. -/)]
def recorded [DecidableEq R] [DecidableEq A] (D : Finset (R × A)) (r : R) : Finset A :=
  (D.filter fun p => p.1 = r).image Prod.snd

@[blueprint "def:mem-learner"
  (statement := /-- The \emph{memorizing learner}: at the value $r$ of the representation it
    returns the action recorded at $r$ if exactly one action is recorded (or none, in which
    case the list is empty), and the empty list if the records disagree:
    $L_{\mathrm{mem}}(D,r):=\mathrm{rec}(D,r)$ if $|\mathrm{rec}(D,r)|\le 1$, and
    $\emptyset$ otherwise. Its lists have at most one action. -/)]
def memLearner [DecidableEq R] [DecidableEq A] (D : Finset (R × A)) (r : R) : Finset A :=
  if (recorded D r).card ≤ 1 then recorded D r else ∅

@[blueprint "def:window"
  (statement := /-- The \emph{window} representation: $W_c(s)$ is the list of the first $c$
    goals of the flat state $s$ (the whole state if it has fewer than $c$ goals). $W_1$ is
    the block-local state and $W_c$ with $c\ge m$ is the flat state. -/)]
def window (c : ℕ) (s : List J) : List J := s.take c

@[blueprint "def:pos-window"
  (statement := /-- The \emph{position-wise window} representation:
    $W^{\mathrm{pos}}_c(s):=(|s|,W_c(s))$, the first $c$ goals of the flat state $s$ together
    with the number $|s|$ of remaining goals. Since the state at position $i$ of a theorem
    with $m$ blocks has $m-i$ goals, this representation records the position: a learner on
    it does not share what it learns between positions. -/)]
def posWindow (c : ℕ) (s : List J) : ℕ × List J := (s.length, s.take c)

end LeanStatProve.Hier
