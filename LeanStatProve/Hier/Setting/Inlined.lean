import LeanStatProve.Hier.Setting.ContextGeneral
import LeanStatProve.Hier.Setting.Representation

/-!
# Proofs with reuse, inlined proofs and randomized learners (definitions)

The family: a theorem is a word `x = (x_0, …, x_{d-1})` of types in `J`, and its goals are the
suffixes `suffix x i`. At the goal `suffix x i` the action `θ (x i)` is the only valid one; it
replaces the goal by `c i` copies of `suffix x (i+1)`, or closes it if `i = d - 1`. The proof
without lemmas is a tree: its nodes of level `i` are indexed by addresses `(r_0, …, r_{i-1})`
with `r_j < c j`, and all of them carry the goal `suffix x i`.

* `Node c d`: the nodes of the inlined proof; `Node.root`.
* `nodeData φ θ xs`: the training data, one pair (representation of the node, action) for every
  node of the inlined proof of every training theorem, as a multiset.
* `NodeSucc φ L θ xs x`: the prover of the learner `L` proves the test theorem `x`.
* `IsOpaque φ`: the representation determines the goal of the node.
* `IsRandomEquivariant P L`: a randomized learner that treats the values of the representation
  as opaque tokens, in distribution.
* `succProb`: the success probability of a randomized learner over training theorems, test
  theorem and the randomness of the learner.

This module contains definitions only.
-/

open MeasureTheory

namespace LeanStatProve.Hier

variable {J A R : Type*}

@[blueprint "def:node"
  (statement := /-- Let $c_0,c_1,\dots$ be multiplicities. A \emph{node} of the inlined proof of a
    theorem of depth $d$ is a level $i<d$ together with an \emph{address}
    $r=(r_0,\dots,r_{i-1})$, $r_j<c_j$. The node carries the goal
    $(x_i,\dots,x_{d-1})$. -/)]
abbrev Node (c : ℕ → ℕ) (d : ℕ) : Type :=
  Σ i : Fin d, (j : Fin (i : ℕ)) → Fin (c j)

@[blueprint "def:node-root"
  (statement := /-- The root of the inlined proof: level $0$ and the empty address. -/)]
def Node.root (c : ℕ → ℕ) {d : ℕ} (hd : 0 < d) : Node c d :=
  ⟨⟨0, hd⟩, fun j => Fin.elim0 (j : Fin 0)⟩

@[blueprint "def:node-data"
  (statement := /-- A \emph{representation} $\varphi$ maps a node and a theorem to what the learner
    sees. The training data of the theorems $x^{(1)},\dots,x^{(N)}$ is the multiset of the pairs
    $\bigl(\varphi(r,x^{(k)}),\theta(x^{(k)}_i)\bigr)$ over all $k$ and all nodes $(i,r)$ of the
    inlined proof. -/)]
def nodeData {c : ℕ → ℕ} {d N : ℕ} (φ : Node c d → (Fin d → J) → R) (θ : J → A)
    (xs : Fin N → Fin d → J) : Multiset (R × A) :=
  (Finset.univ : Finset (Fin N × Node c d)).val.map fun q =>
    (φ q.2 (xs q.1), θ (xs q.1 q.2.1))

@[blueprint "def:node-succ"
  (statement := /-- The prover of a learner $L$ on the representation $\varphi$ proves the test
    theorem $x$ if and only if $\theta(x_i)\in L(D,\varphi(r,x))$ at every node $(i,r)$ of the
    inlined proof of $x$, where $D$ is the training data. -/)]
def NodeSucc {c : ℕ → ℕ} {d N : ℕ} (φ : Node c d → (Fin d → J) → R)
    (L : Multiset (R × A) → R → Finset A) (θ : J → A) (xs : Fin N → Fin d → J)
    (x : Fin d → J) : Prop :=
  ∀ ν : Node c d, θ (x ν.1) ∈ L (nodeData φ θ xs) (φ ν x)

@[blueprint "def:opaque-representation"
  (statement := /-- A representation is \emph{opaque} if its value at a node determines the goal
    $(x_i,\dots,x_{d-1})$ of the node. Examples: the goal itself, the pair of address and goal,
    the list of all goals that are open when the node is reached. -/)]
def IsOpaque {c : ℕ → ℕ} {d : ℕ} (φ : Node c d → (Fin d → J) → R) : Prop :=
  ∃ g : R → List J, ∀ ν x, g (φ ν x) = suffix x ν.1

@[blueprint "def:mem-node-learner"
  (statement := /-- The memorizing learner on a multiset of pairs: the action recorded at the
    queried value if there is exactly one, the empty list otherwise. -/)]
def memNode [DecidableEq R] [DecidableEq A] (D : Multiset (R × A)) (z : R) : Finset A :=
  memLearner D.toFinset z

@[blueprint "def:random-equivariant"
  (statement := /-- A \emph{randomized learner} is a family of learners $L_\omega$ indexed by a
    probability space. It is \emph{permutation-equivariant} if $L_\omega(\sigma D,\sigma z)$ and
    $L_\omega(D,z)$ have the same distribution for every permutation $\sigma$ of the values of the
    representation, where $\sigma$ acts on the first components of $D$. -/)]
structure IsRandomEquivariant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L : Ω → Multiset (R × A) → R → Finset A) : Prop where
  /-- The list at a query is a random variable. -/
  meas : ∀ D z Λ, MeasurableSet {ω | L ω D z = Λ}
  /-- Renaming the values does not change the distribution of the answer. -/
  equivariant : ∀ (σ : Equiv.Perm R) (D : Multiset (R × A)) (z : R) (Λ : Finset A),
    P {ω | L ω (D.map (Prod.map σ id)) (σ z) = Λ} = P {ω | L ω D z = Λ}

@[blueprint "def:succ-prob"
  (statement := /-- The success probability of a randomized learner when the $N$ training theorems
    and the test theorem are independent with distribution $\mu$. -/)]
noncomputable def succProb {Ω : Type*} [MeasurableSpace Ω] [Fintype J]
    {c : ℕ → ℕ} {d : ℕ} (P : Measure Ω) (μ : (Fin d → J) → ℝ) (N : ℕ)
    (φ : Node c d → (Fin d → J) → R)
    (L : Ω → Multiset (R × A) → R → Finset A) (θ : J → A) : ℝ :=
  ∑ xs : Fin N → Fin d → J, ∑ x : Fin d → J,
    piWeight μ xs * μ x * P.real {ω | NodeSucc φ (L ω) θ xs x}

end LeanStatProve.Hier
