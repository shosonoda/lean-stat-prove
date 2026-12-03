import LeanStatProve.Setting.VerifierSystem
import LeanStatProve.Hier.Setting.Decision

/-!
# Goal systems, backward search, memoization and top-`k` search (definitions)

* `VerifierSystem.ReachIn`: budgeted provability when the actions are restricted to lists
  `K x` (exhaustive top-`k` search of depth `t`), and the decision process of a teacher
  proof given as an action list.
* `GoalSystem`: a backward (goal-directed) proof system; an action applied to a goal
  replaces it by a list of subgoals.
* `GoalSystem.flat`: the verifier system whose states are stacks of open goals. Its proofs
  are tree-like: a goal occurring twice is proved twice.
* `GoalSystem.memo`: the verifier system with a memo table of proved goals and a `reuse`
  action. Its proofs are DAG-like: a goal is proved once and reused.
* `cutSystem`, `conjPow`: the family of the cut-elimination example.
* `tableSystem`: the family in which blocks recur in different contexts.

This module contains definitions only.
-/

open Set

namespace LeanStatProve

namespace VerifierSystem

variable {X A : Type*}

@[blueprint "def:reach-in"
  (statement := /-- \emph{Provability by top-$k$ search.} For lists $K(x)\subseteq\mathcal A$,
    $\mathrm{Prov}^K_t(x)$ holds when a solved state can be reached from $x$ within $t$
    verifier calls using at every visited state $y$ only actions of $K(y)$:
    $\mathrm{Prov}^K_0(x)\iff x\in\mathsf G$ and
    $\mathrm{Prov}^K_{t+1}(x)\iff x\in\mathsf G\ \lor\ \exists a\in K(x),\
      \mathrm{Prov}^K_t(F(x,a))$.
    Exhaustive search of depth $t$ over the lists finds a proof exactly when
    $\mathrm{Prov}^K_t(x)$ holds. -/)]
def ReachIn (S : VerifierSystem X A) (K : X → Set A) : ℕ → X → Prop
  | 0, x => x ∈ S.solved
  | t + 1, x => x ∈ S.solved ∨ ∃ a, a ∈ K x ∧ S.ReachIn K t (S.step x a)

@[blueprint "def:proof-process"
  (statement := /-- The decision process of a teacher proof given as a random action list
    $a_1,\dots,a_L$ from a random initial state $x_0$: the $i$-th decision is the pair of the
    state $F^*(x_0,a_1\cdots a_i)$ reached after $i$ actions and the next action $a_{i+1}$. -/)]
def proofProcess {Ω : Type*} [Inhabited A] (S : VerifierSystem X A) (x₀ : Ω → X)
    (as : Ω → List A) : Hier.DecisionProcess Ω X A where
  len ω := (as ω).length
  dec i ω := (S.run (x₀ ω) ((as ω).take i), (as ω).getD i default)

end VerifierSystem

namespace Hier

@[blueprint "def:goal-system"
  (statement := /-- A \emph{goal system} (backward proof system) on goals $\mathcal G$ and
    actions $\mathcal A$: applying a valid action $a$ to a goal $g$ replaces it by a finite
    list of subgoals $\mathrm{expand}(g,a)$; invalid actions are rejected. -/)]
structure GoalSystem (G A : Type*) where
  /-- The subgoals produced by an action, or `none` if the action is invalid. -/
  expand : G → A → Option (List G)

namespace GoalSystem

variable {G A : Type*}

/-- The transition of the flat system: apply the action to the first open goal. -/
def flatStep (Γ : GoalSystem G A) : Option (List G) → A → Option (List G)
  | some (g :: rest), a => (Γ.expand g a).map (· ++ rest)
  | _, _ => none

@[blueprint "def:flat-system"
  (statement := /-- The \emph{flat (tree-like) verifier system} of a goal system. A state is
    a stack of open goals or the failure state; an action is applied to the first open goal,
    which is replaced by its subgoals; the solved state is the empty stack. Two occurrences
    of the same goal are proved separately. -/)]
def flat (Γ : GoalSystem G A) : VerifierSystem (Option (List G)) A where
  step := Γ.flatStep
  solved := {some []}

/-- An entry of the stack of the memoized system: an open goal, or a marker recording that
the proof of a goal is complete once all entries above it have been processed. -/
inductive Item (G : Type*) where
  /-- An open goal. -/
  | goal (g : G)
  /-- A marker: the goal `g` is proved when this entry reaches the top of the stack. -/
  | done (g : G)

/-- Remove the markers at the top of the stack and record their goals in the memo table. -/
def settle [DecidableEq G] : List (Item G) → Finset G → List (Item G) × Finset G
  | Item.done g :: rest, m => settle rest (insert g m)
  | [], m => ([], m)
  | Item.goal g :: rest, m => (Item.goal g :: rest, m)

/-- The transition of the memoized system. -/
def memoStep [DecidableEq G] (Γ : GoalSystem G A) :
    Option (List (Item G) × Finset G) → A ⊕ Unit → Option (List (Item G) × Finset G)
  | some (Item.goal g :: rest, m), Sum.inl a =>
      (Γ.expand g a).map fun gs => settle (gs.map Item.goal ++ Item.done g :: rest) m
  | some (Item.goal g :: rest, m), Sum.inr () =>
      if g ∈ m then some (settle rest m) else none
  | _, _ => none

@[blueprint "def:memo-system"
  (statement := /-- The \emph{memoized (DAG-like) verifier system} of a goal system. A state
    consists of a stack of open goals and a memo table of proved goals. Besides the actions
    of the goal system there is one further action, \emph{reuse}, which discharges the first
    open goal if it is in the memo table. When the proof of a goal is complete the goal is
    added to the memo table (at no cost). The solved states are those with an empty stack.
    This is the high-level layer: a goal proved once can be consumed many times. -/)]
def memo [DecidableEq G] (Γ : GoalSystem G A) :
    VerifierSystem (Option (List (Item G) × Finset G)) (A ⊕ Unit) where
  step := Γ.memoStep
  solved := {x | ∃ m, x = some ([], m)}

end GoalSystem

/-! ### The cut-elimination family -/

@[blueprint "def:cut-formula"
  (statement := /-- Formulas of the cut-elimination example: the atoms $B_1,\dots$ of an
    implication chain $A\to B_1\to B_2\to\cdots$ (here \texttt{chain}~$i$ stands for
    $B_{i+1}$) and conjunctions. -/)]
inductive Fm where
  /-- `chain i` is the atom `B_{i+1}` of the implication chain. -/
  | chain (i : ℕ)
  /-- Conjunction. -/
  | conj (l r : Fm)
  deriving DecidableEq

/-- The actions of the cut-elimination example. -/
inductive CutAct where
  /-- Backward use of an implication of the chain. -/
  | apply
  /-- Conjunction introduction. -/
  | split
  deriving DecidableEq

@[blueprint "def:cut-system"
  (statement := /-- The goal system of the cut-elimination example, for the context
    $\Gamma=\{A,\ A\to B_1,\ B_1\to B_2,\dots\}$. The goal $B_{i+1}$ ($i\ge 1$) is reduced to
    $B_i$ by backward use of $B_i\to B_{i+1}$; the goal $B_1$ is closed by $A\to B_1$ and
    the assumption $A$; the goal $\varphi\wedge\psi$ is split into $\varphi$ and $\psi$. -/)]
def cutSystem : GoalSystem Fm CutAct where
  expand
    | Fm.chain 0, CutAct.apply => some []
    | Fm.chain (i + 1), CutAct.apply => some [Fm.chain i]
    | Fm.conj l r, CutAct.split => some [l, r]
    | _, _ => none

@[blueprint "def:conj-pow"
  (statement := /-- The target formulas $B^{(0)}:=B$ and $B^{(d+1)}:=B^{(d)}\wedge B^{(d)}$,
    where $B=B_{\ell}$ is the end of an implication chain with $\ell$ links
    (\texttt{conjPow}~$\ell'$~$d$ with $\ell=\ell'+1$). -/)]
def conjPow (ℓ' : ℕ) : ℕ → Fm
  | 0 => Fm.chain ℓ'
  | d + 1 => Fm.conj (conjPow ℓ' d) (conjPow ℓ' d)

@[blueprint "def:fm-cost"
  (statement := /-- The size of the (unique) tree-like backward proof of a formula:
    $\mathrm{cost}(B_{i})=i$ and
    $\mathrm{cost}(\varphi\wedge\psi)=1+\mathrm{cost}(\varphi)+\mathrm{cost}(\psi)$. -/)]
def Fm.cost : Fm → ℕ
  | Fm.chain i => i + 1
  | Fm.conj l r => 1 + l.cost + r.cost

/-! ### Blocks recurring in different contexts -/

@[blueprint "def:table-system"
  (statement := /-- The goal system of a \emph{rule table} $\theta:\mathcal J\to\mathcal A$:
    a goal is a block type $j\in\mathcal J$, and it is closed exactly by the action
    $\theta(j)$. In the flat system of this goal system a theorem is a list
    $(j_1,\dots,j_m)$ of blocks, and the state in which block $j_i$ is attacked is the
    whole list $(j_i,\dots,j_m)$ of remaining goals: the same block occurs in many
    different contexts. -/)]
def tableSystem {J A : Type*} [DecidableEq A] (θ : J → A) : GoalSystem J A where
  expand j a := if a = θ j then some [] else none

end Hier

end LeanStatProve
