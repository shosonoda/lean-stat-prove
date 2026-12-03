import LeanStatProve.Hier.Setting.GoalSystem
import LeanStatProve.MDP.Bellman

/-!
# Tree-like versus DAG-like proofs: a budget separation

* The memoized system proves exactly the goals of the flat system (`memo_reach_of_flat_reach`,
  `flat_provable_of_memo_reach`): the high-level layer adds no logical strength.
* In the cut-elimination family the shortest flat proof of `B^(d)` has exactly
  `2^d (ℓ + 1) - 1` steps (`cut_flat_reach_iff`, `cut_flat_lstar`), while the memoized system
  has a proof with `ℓ + 2 d` steps (`cut_memo_reach`).
* Hence for every budget in between no flat policy succeeds, whereas the memoized system
  has a proof (`budget_separation`).
-/

open Set

namespace LeanStatProve.Hier

open GoalSystem

/-! ### The flat system -/

section Flat

variable {G A : Type*}

@[blueprint "lem:flat-not-reach-none"
  (statement := /-- In the flat system the failure state $\bot$ is never proved:
    $\neg\mathrm{Prov}_t(\bot)$ for every budget $t$. -/)]
theorem flat_not_reach_none (Γ : GoalSystem G A) (t : ℕ) : ¬ Γ.flat.Reach t none := by
  /-- Induction on $t$: $\bot$ is not solved and every action maps $\bot$ to $\bot$. -/
  induction t with
  | zero =>
    intro h
    have h' : (none : Option (List G)) = some [] := h
    exact Option.some_ne_none _ h'.symm
  | succ t ih =>
    intro h
    rcases (Γ.flat.reach_succ t none).1 h with h | ⟨a, ha⟩
    · have h' : (none : Option (List G)) = some [] := h
      exact Option.some_ne_none _ h'.symm
    · exact ih ha

@[blueprint "lem:flat-solved-iff"
  (statement := /-- A stack of goals is a solved state of the flat system if and only if it
    is empty. -/)]
theorem flat_solved_iff (Γ : GoalSystem G A) (gs : List G) :
    some gs ∈ Γ.flat.solved ↔ gs = [] := by
  constructor
  · intro h
    have h' : some gs = some [] := h
    exact Option.some.inj h'
  · rintro rfl
    exact (rfl : (some [] : Option (List G)) = some [])

@[blueprint "lem:flat-reach-succ-cons"
  (statement := /-- \emph{One step of the flat system.} A nonempty stack
    $g,g_2,\dots,g_n$ can be proved within $t+1$ steps if and only if some valid action $a$
    on $g$, with subgoals $\mathrm{expand}(g,a)=(h_1,\dots,h_k)$, leads to a stack
    $h_1,\dots,h_k,g_2,\dots,g_n$ that can be proved within $t$ steps. -/)]
theorem flat_reach_succ_cons (Γ : GoalSystem G A) (t : ℕ) (g : G) (rest : List G) :
    Γ.flat.Reach (t + 1) (some (g :: rest)) ↔
      ∃ a gs, Γ.expand g a = some gs ∧ Γ.flat.Reach t (some (gs ++ rest)) := by
  constructor
  · intro h
    /-- A nonempty stack is not solved, so a first action $a$ is played; if it is invalid
    the next state is $\bot$, which is never proved. -/
    rcases (Γ.flat.reach_succ t _).1 h with h | ⟨a, ha⟩
    · exact absurd ((flat_solved_iff Γ _).1 h) (List.cons_ne_nil g rest)
    · have ha' : Γ.flat.Reach t ((Γ.expand g a).map (· ++ rest)) := ha
      cases he : Γ.expand g a with
      | none =>
        rw [he] at ha'
        exact absurd ha' (flat_not_reach_none Γ t)
      | some gs =>
        rw [he] at ha'
        exact ⟨a, gs, he, ha'⟩
  · rintro ⟨a, gs, he, h⟩
    refine (Γ.flat.reach_succ t _).2 (Or.inr ⟨a, ?_⟩)
    change Γ.flat.Reach t ((Γ.expand g a).map (· ++ rest))
    rw [he]
    exact h

@[blueprint "lem:flat-reach-append"
  (statement := /-- \emph{Frame lemma.} If the stack $g_1,\dots,g_n$ can be proved within $t$
    steps and the stack $h_1,\dots,h_k$ within $t'$ steps in the flat system, then the stack
    $g_1,\dots,g_n,h_1,\dots,h_k$ can be proved within $t+t'$ steps. -/)]
theorem flat_reach_append (Γ : GoalSystem G A) {t t' : ℕ} {gs rest : List G}
    (h : Γ.flat.Reach t (some gs)) (h' : Γ.flat.Reach t' (some rest)) :
    Γ.flat.Reach (t + t') (some (gs ++ rest)) := by
  /-- Induction on $t$, generalizing the first stack. If the first stack is empty, use
  monotonicity in the budget. Otherwise its proof starts with an action on $g_1$; the same
  action is played on the long stack and the induction hypothesis applies to the rest. -/
  induction t generalizing gs with
  | zero =>
    obtain rfl : gs = [] := (flat_solved_iff Γ gs).1 h
    rw [Nat.zero_add]
    exact h'
  | succ t ih =>
    cases gs with
    | nil => exact Γ.flat.reach_mono (Nat.le_add_left t' (t + 1)) h'
    | cons g gs' =>
      obtain ⟨a, sub, he, hr⟩ := (flat_reach_succ_cons Γ t g gs').1 h
      have h1 : Γ.flat.Reach (t + t') (some (sub ++ (gs' ++ rest))) := by
        rw [← List.append_assoc]
        exact ih hr
      rw [show t + 1 + t' = t + t' + 1 by omega]
      exact (flat_reach_succ_cons Γ (t + t') g (gs' ++ rest)).2 ⟨a, sub, he, h1⟩

@[blueprint "def:flat-provable"
  (statement := /-- A goal $g$ is \emph{provable} in the flat system if the one-goal stack
    $g$ can be proved with some budget: $\exists t,\ \mathrm{Prov}_t(g)$. -/)]
def FlatProvable (Γ : GoalSystem G A) (g : G) : Prop :=
  ∃ t, Γ.flat.Reach t (some [g])

@[blueprint "lem:flat-reach-of-forall-provable"
  (statement := /-- If every goal of a stack is provable in the flat system, then the stack
    can be proved in the flat system with some budget. -/)]
theorem flat_reach_of_forall_provable (Γ : GoalSystem G A) (gs : List G)
    (h : ∀ g ∈ gs, FlatProvable Γ g) : ∃ t, Γ.flat.Reach t (some gs) := by
  /-- Induction on the stack, concatenating the proofs by the frame lemma. -/
  induction gs with
  | nil => exact ⟨0, (flat_solved_iff Γ []).2 rfl⟩
  | cons g gs ih =>
    obtain ⟨t1, h1⟩ := h g (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨t2, h2⟩ := ih fun g' hg' => h g' (List.mem_cons.2 (Or.inr hg'))
    exact ⟨t1 + t2, flat_reach_append Γ h1 h2⟩

@[blueprint "lem:flat-provable-of-expand"
  (statement := /-- If a valid action reduces the goal $g$ to subgoals that are all provable
    in the flat system, then $g$ is provable in the flat system. -/)]
theorem flatProvable_of_expand (Γ : GoalSystem G A) {g : G} {a : A} {gs : List G}
    (he : Γ.expand g a = some gs) (h : ∀ g' ∈ gs, FlatProvable Γ g') : FlatProvable Γ g := by
  obtain ⟨t, ht⟩ := flat_reach_of_forall_provable Γ gs h
  refine ⟨t + 1, (flat_reach_succ_cons Γ t g []).2 ⟨a, gs, he, ?_⟩⟩
  rw [List.append_nil]
  exact ht

/-! ### Stacks of the memoized system -/

@[blueprint "def:goals-of"
  (statement := /-- The list of open goals of a stack of the memoized system, obtained by
    erasing the markers. -/)]
def goalsOf : List (Item G) → List G
  | [] => []
  | Item.goal g :: rest => g :: goalsOf rest
  | Item.done _ :: rest => goalsOf rest

@[blueprint "lem:goals-of-map-goal-append"
  (statement := /-- The open goals of the stack $g_1,\dots,g_n$ followed by a stack $s$ are
    $g_1,\dots,g_n$ followed by the open goals of $s$. -/)]
theorem goalsOf_map_goal_append (gs : List G) (st : List (Item G)) :
    goalsOf (gs.map Item.goal ++ st) = gs ++ goalsOf st := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change g :: goalsOf (gs.map Item.goal ++ st) = g :: (gs ++ goalsOf st)
    rw [ih]

@[blueprint "lem:goals-of-map-goal"
  (statement := /-- The open goals of the stack $g_1,\dots,g_n$ (without markers) are
    $g_1,\dots,g_n$. -/)]
theorem goalsOf_map_goal (gs : List G) : goalsOf (gs.map Item.goal) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change g :: goalsOf (gs.map Item.goal) = g :: gs
    rw [ih]

@[blueprint "def:settled"
  (statement := /-- A stack of the memoized system is \emph{settled} if it is empty or its
    first entry is an open goal (not a marker). The stacks of the reachable states are
    settled. -/)]
def Settled : List (Item G) → Prop
  | [] => True
  | Item.goal _ :: _ => True
  | Item.done _ :: _ => False

@[blueprint "lem:settled-map-goal"
  (statement := /-- A stack without markers is settled. -/)]
theorem settled_map_goal (gs : List G) : Settled (gs.map Item.goal) := by
  cases gs <;> exact trivial

@[blueprint "lem:eq-nil-of-settled"
  (statement := /-- A settled stack without open goals is empty. -/)]
theorem eq_nil_of_settled_of_goalsOf (st : List (Item G)) (hs : Settled st)
    (hg : goalsOf st = []) : st = [] := by
  cases st with
  | nil => rfl
  | cons x rest =>
    cases x with
    | goal g => exact absurd hg (List.cons_ne_nil g (goalsOf rest))
    | done g => exact False.elim hs

@[blueprint "def:markers-ok"
  (statement := /-- The invariant of the unfolding argument, for a property $P$ of goals. A
    stack of the memoized system satisfies $\mathrm{Inv}_P$ if for every marker
    $\mathrm{done}(g)$ of the stack: if all open goals above the marker satisfy $P$, then
    $P(g)$. Recursively: the empty stack satisfies $\mathrm{Inv}_P$;
    $\mathrm{goal}(g)::s$ satisfies it iff $P(g)\Rightarrow\mathrm{Inv}_P(s)$;
    $\mathrm{done}(g)::s$ satisfies it iff $P(g)$ and $\mathrm{Inv}_P(s)$. -/)]
def MarkersOK (P : G → Prop) : List (Item G) → Prop
  | [] => True
  | Item.goal g :: rest => P g → MarkersOK P rest
  | Item.done g :: rest => P g ∧ MarkersOK P rest

@[blueprint "lem:markers-ok-map-goal-append"
  (statement := /-- If the stack $s$ satisfies $\mathrm{Inv}_P$ as soon as $g_1,\dots,g_n$
    all satisfy $P$, then the stack $g_1,\dots,g_n$ followed by $s$ satisfies
    $\mathrm{Inv}_P$. -/)]
theorem markersOK_map_goal_append (P : G → Prop) (gs : List G) (st : List (Item G))
    (h : (∀ g ∈ gs, P g) → MarkersOK P st) : MarkersOK P (gs.map Item.goal ++ st) := by
  induction gs with
  | nil => exact h fun g hg => absurd hg List.not_mem_nil
  | cons g gs ih =>
    change P g → MarkersOK P (gs.map Item.goal ++ st)
    intro hg
    refine ih fun hgs => h fun g' hg' => ?_
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact hg
    · exact hgs g' hg'

end Flat

/-! ### The memoized system -/

section General

variable {G A : Type*} [DecidableEq G]

@[blueprint "lem:memo-not-reach-none"
  (statement := /-- In the memoized system the failure state $\bot$ is never proved:
    $\neg\mathrm{Prov}_t(\bot)$ for every budget $t$. -/)]
theorem memo_not_reach_none (Γ : GoalSystem G A) (t : ℕ) : ¬ Γ.memo.Reach t none := by
  /-- Induction on $t$: $\bot$ is not solved and every action maps $\bot$ to $\bot$. -/
  induction t with
  | zero =>
    intro h
    obtain ⟨m, hm⟩ : ∃ m, (none : Option (List (Item G) × Finset G)) = some ([], m) := h
    exact Option.some_ne_none _ hm.symm
  | succ t ih =>
    intro h
    rcases (Γ.memo.reach_succ t none).1 h with h | ⟨a, ha⟩
    · obtain ⟨m, hm⟩ : ∃ m, (none : Option (List (Item G) × Finset G)) = some ([], m) := h
      exact Option.some_ne_none _ hm.symm
    · have hstep : Γ.memo.step none a = none := by cases a <;> rfl
      rw [hstep] at ha
      exact ih ha

@[blueprint "lem:memo-solved-iff"
  (statement := /-- A state of the memoized system (a stack with a memo table) is solved if
    and only if its stack is empty. -/)]
theorem memo_solved_iff (Γ : GoalSystem G A) (st : List (Item G)) (m : Finset G) :
    some (st, m) ∈ Γ.memo.solved ↔ st = [] := by
  constructor
  · intro h
    obtain ⟨m', hm'⟩ : ∃ m', some (st, m) = some (([] : List (Item G)), m') := h
    exact (Prod.mk.inj (Option.some.inj hm')).1
  · rintro rfl
    exact (⟨m, rfl⟩ : ∃ m', some (([] : List (Item G)), m) = some ([], m'))

@[blueprint "lem:memo-reach-of-expand"
  (statement := /-- \emph{A proof step of the memoized system.} If
    $\mathrm{expand}(g,a)=(h_1,\dots,h_k)$ and the state obtained from the stack
    $h_1,\dots,h_k,\mathrm{done}(g),s$ by settling the markers at the top can be proved
    within $t$ steps, then the state with stack $g,s$ can be proved within $t+1$ steps. -/)]
theorem memo_reach_of_expand (Γ : GoalSystem G A) {t : ℕ} {g : G} {a : A} {gs : List G}
    {rest : List (Item G)} {m : Finset G} (he : Γ.expand g a = some gs)
    (h : Γ.memo.Reach t (some (settle (gs.map Item.goal ++ Item.done g :: rest) m))) :
    Γ.memo.Reach (t + 1) (some (Item.goal g :: rest, m)) := by
  refine (Γ.memo.reach_succ t _).2 (Or.inr ⟨Sum.inl a, ?_⟩)
  change Γ.memo.Reach t
    ((Γ.expand g a).map fun gs => settle (gs.map Item.goal ++ Item.done g :: rest) m)
  rw [he]
  exact h

@[blueprint "lem:memo-reach-of-reuse"
  (statement := /-- \emph{A reuse step of the memoized system.} If the goal $g$ is in the
    memo table $m$ and the state obtained from the stack $s$ and $m$ by settling the markers
    at the top can be proved within $t$ steps, then the state with stack $g,s$ and table $m$
    can be proved within $t+1$ steps. -/)]
theorem memo_reach_of_reuse (Γ : GoalSystem G A) {t : ℕ} {g : G} {rest : List (Item G)}
    {m : Finset G} (hg : g ∈ m) (h : Γ.memo.Reach t (some (settle rest m))) :
    Γ.memo.Reach (t + 1) (some (Item.goal g :: rest, m)) := by
  refine (Γ.memo.reach_succ t _).2 (Or.inr ⟨Sum.inr (), ?_⟩)
  change Γ.memo.Reach t (if g ∈ m then some (settle rest m) else none)
  rw [ite_eq_left hg]
  exact h

@[blueprint "lem:memo-reach-succ-cases"
  (statement := /-- \emph{Inversion of a step of the memoized system.} If the state with
    stack $s$ and memo table $m$ can be proved within $t+1$ steps, then either $s$ is empty,
    or $s=g,s'$ and a valid action $a$ with $\mathrm{expand}(g,a)=(h_1,\dots,h_k)$ leads to
    the settled form of $h_1,\dots,h_k,\mathrm{done}(g),s'$, which can be proved within $t$
    steps, or $s=g,s'$ with $g\in m$ and the settled form of $s'$ can be proved within $t$
    steps. -/)]
theorem memo_reach_succ_cases (Γ : GoalSystem G A) {t : ℕ} {st : List (Item G)}
    {m : Finset G} (h : Γ.memo.Reach (t + 1) (some (st, m))) :
    st = [] ∨
      (∃ g rest a gs, st = Item.goal g :: rest ∧ Γ.expand g a = some gs ∧
        Γ.memo.Reach t (some (settle (gs.map Item.goal ++ Item.done g :: rest) m))) ∨
      (∃ g rest, st = Item.goal g :: rest ∧ g ∈ m ∧
        Γ.memo.Reach t (some (settle rest m))) := by
  /-- Either the state is solved (empty stack) or an action is played. Every action on a
  stack that is empty or starts with a marker, every invalid action and every reuse of a
  goal outside the table leads to $\bot$, which is never proved. -/
  rcases (Γ.memo.reach_succ t _).1 h with h | ⟨a, ha⟩
  · exact Or.inl ((memo_solved_iff Γ st m).1 h)
  · cases st with
    | nil => exact Or.inl rfl
    | cons x rest =>
      cases x with
      | done g =>
        have hstep : Γ.memo.step (some (Item.done g :: rest, m)) a = none := by
          cases a <;> rfl
        rw [hstep] at ha
        exact absurd ha (memo_not_reach_none Γ t)
      | goal g =>
        cases a with
        | inl a =>
          have ha' : Γ.memo.Reach t ((Γ.expand g a).map fun gs =>
              settle (gs.map Item.goal ++ Item.done g :: rest) m) := ha
          cases he : Γ.expand g a with
          | none =>
            rw [he] at ha'
            exact absurd ha' (memo_not_reach_none Γ t)
          | some gs =>
            rw [he] at ha'
            exact Or.inr (Or.inl ⟨g, rest, a, gs, rfl, he, ha'⟩)
        | inr u =>
          have ha' : Γ.memo.Reach t (if g ∈ m then some (settle rest m) else none) := ha
          by_cases hg : g ∈ m
          · rw [ite_eq_left hg] at ha'
            exact Or.inr (Or.inr ⟨g, rest, rfl, hg, ha'⟩)
          · rw [ite_eq_right hg] at ha'
            exact absurd ha' (memo_not_reach_none Γ t)

@[blueprint "lem:goals-of-settle"
  (statement := /-- Settling the markers at the top of a stack does not change its list of
    open goals. -/)]
theorem goalsOf_settle (st : List (Item G)) (m : Finset G) :
    goalsOf (settle st m).1 = goalsOf st := by
  induction st generalizing m with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | goal g => rfl
    | done g => exact ih (insert g m)

@[blueprint "lem:settled-settle"
  (statement := /-- The stack obtained by settling the markers at the top of a stack is
    settled. -/)]
theorem settled_settle (st : List (Item G)) (m : Finset G) : Settled (settle st m).1 := by
  induction st generalizing m with
  | nil => exact trivial
  | cons x rest ih =>
    cases x with
    | goal g => exact trivial
    | done g => exact ih (insert g m)

@[blueprint "lem:markers-ok-settle"
  (statement := /-- Settling preserves the invariant: if the stack $s$ satisfies
    $\mathrm{Inv}_P$ and every goal of the memo table $m$ satisfies $P$, then the same holds
    for the stack and the table obtained by settling the markers at the top of $s$. -/)]
theorem markersOK_settle (P : G → Prop) (st : List (Item G)) (m : Finset G)
    (hst : MarkersOK P st) (hm : ∀ g ∈ m, P g) :
    MarkersOK P (settle st m).1 ∧ ∀ g ∈ (settle st m).2, P g := by
  /-- Induction on the stack. A marker $\mathrm{done}(g)$ at the top has no open goal above
  it, so $P(g)$ holds by the invariant and $g$ can be inserted into the table. -/
  induction st generalizing m with
  | nil => exact ⟨trivial, hm⟩
  | cons x rest ih =>
    cases x with
    | goal g => exact ⟨hst, hm⟩
    | done g =>
      have hst' : P g ∧ MarkersOK P rest := hst
      refine ih (insert g m) hst'.2 fun g' hg' => ?_
      rcases Finset.mem_insert.1 hg' with rfl | hg'
      · exact hst'.1
      · exact hm g' hg'

@[blueprint "lem:memo-reach-of-flat-reach-aux"
  (statement := /-- Let $s$ be a settled stack of the memoized system whose list of open
    goals is $g_1,\dots,g_n$. If the stack $g_1,\dots,g_n$ can be proved in the flat system
    within $t$ steps, then the state with stack $s$ and an arbitrary memo table can be
    proved in the memoized system within $t$ steps. -/)]
theorem memo_reach_of_flat_reach_aux (Γ : GoalSystem G A) {t : ℕ} {st : List (Item G)}
    (hs : Settled st) (h : Γ.flat.Reach t (some (goalsOf st))) (m : Finset G) :
    Γ.memo.Reach t (some (st, m)) := by
  /-- Induction on $t$, generalizing the stack and the table. -/
  induction t generalizing st m with
  | zero =>
    /-- \emph{Budget $0$.} The flat stack is empty, and a settled stack without open goals
    is empty, hence solved. -/
    have hnil : st = [] := eq_nil_of_settled_of_goalsOf st hs ((flat_solved_iff Γ _).1 h)
    exact (memo_solved_iff Γ st m).2 hnil
  | succ t ih =>
    cases st with
    | nil => exact Γ.memo.reach_of_solved ((memo_solved_iff Γ [] m).2 rfl) _
    | cons x rest =>
      cases x with
      | done g => exact False.elim hs
      | goal g =>
        /-- \emph{Budget $t+1$, stack $g,s'$.} The flat proof starts with a valid action
        $a$ on $g$, with subgoals $h_1,\dots,h_k$. The memoized system plays the same
        action; the new stack is the settled form of $h_1,\dots,h_k,\mathrm{done}(g),s'$,
        which is settled and has the open goals of the new flat stack. Conclude by the
        induction hypothesis. -/
        have h' : Γ.flat.Reach (t + 1) (some (g :: goalsOf rest)) := h
        obtain ⟨a, gs, he, hr⟩ := (flat_reach_succ_cons Γ t g (goalsOf rest)).1 h'
        refine memo_reach_of_expand Γ he ?_
        have key := ih (st := (settle (gs.map Item.goal ++ Item.done g :: rest) m).1)
          (settled_settle _ m)
          (by rw [goalsOf_settle, goalsOf_map_goal_append]; exact hr)
          (settle (gs.map Item.goal ++ Item.done g :: rest) m).2
        exact key

@[blueprint "thm:memo-inclusion"
  (statement := /-- \emph{Memoization never lengthens proofs.} If the stack of goals
    $g_1,\dots,g_n$ can be proved in the flat system within $t$ steps, it can be proved in
    the memoized system within $t$ steps, starting from any memo table. -/)]
theorem memo_reach_of_flat_reach (Γ : GoalSystem G A) {t : ℕ} {gs : List G}
    (h : Γ.flat.Reach t (some gs)) (m : Finset G) :
    Γ.memo.Reach t (some (gs.map Item.goal, m)) := by
  /-- Step 1: the stack $g_1,\dots,g_n$ without markers is settled and its list of open
  goals is $g_1,\dots,g_n$. -/
  have h' : Γ.flat.Reach t (some (goalsOf (gs.map Item.goal))) := by
    rw [goalsOf_map_goal]
    exact h
  /-- Step 2: apply the simulation lemma for settled stacks: the memoized system plays the
  actions of the flat proof, and its stack, with the markers erased, stays equal to the
  flat stack. -/
  exact memo_reach_of_flat_reach_aux Γ (settled_map_goal gs) h' m

@[blueprint "lem:forall-provable-of-memo-reach"
  (statement := /-- Let $P$ be provability in the flat system. If the stack $s$ satisfies
    $\mathrm{Inv}_P$, every goal of the memo table $m$ is provable in the flat system, and
    the state $(s,m)$ can be proved in the memoized system within $t$ steps, then every
    open goal of $s$ is provable in the flat system. -/)]
theorem forall_provable_of_memo_reach (Γ : GoalSystem G A) {t : ℕ} {st : List (Item G)}
    {m : Finset G} (hst : MarkersOK (FlatProvable Γ) st) (hm : ∀ g ∈ m, FlatProvable Γ g)
    (h : Γ.memo.Reach t (some (st, m))) : ∀ g ∈ goalsOf st, FlatProvable Γ g := by
  /-- Induction on $t$, generalizing the state. -/
  induction t generalizing st m with
  | zero =>
    /-- \emph{Budget $0$.} The stack is empty and there is nothing to prove. -/
    obtain rfl : st = [] := (memo_solved_iff Γ st m).1 h
    intro g hg
    exact absurd hg List.not_mem_nil
  | succ t ih =>
    rcases memo_reach_succ_cases Γ h with
      rfl | ⟨g, rest, a, gs, rfl, he, hr⟩ | ⟨g, rest, rfl, hg, hr⟩
    · intro g hg
      exact absurd hg List.not_mem_nil
    · /-- \emph{Proof step} on the stack $g,s'$ with subgoals $h_1,\dots,h_k$. The raw
      stack $h_1,\dots,h_k,\mathrm{done}(g),s'$ satisfies the invariant: if the $h_j$ are
      provable then so is $g$ (by the expansion), which is what the new marker requires
      and what gives the invariant of $s'$. -/
      have hst' : FlatProvable Γ g → MarkersOK (FlatProvable Γ) rest := hst
      have hraw : MarkersOK (FlatProvable Γ) (gs.map Item.goal ++ Item.done g :: rest) :=
        markersOK_map_goal_append _ gs _ fun hgs =>
          And.intro (flatProvable_of_expand Γ he hgs)
            (hst' (flatProvable_of_expand Γ he hgs))
      /-- Settling preserves the invariant, so the induction hypothesis applies: the open
      goals $h_1,\dots,h_k$ and those of $s'$ are provable. Hence $g$ is provable. -/
      obtain ⟨h1, h2⟩ := markersOK_settle _ _ m hraw hm
      have h3 := ih h1 h2 hr
      rw [goalsOf_settle, goalsOf_map_goal_append] at h3
      have hgs : ∀ g' ∈ gs, FlatProvable Γ g' := fun g' hg' =>
        h3 g' (List.mem_append.2 (Or.inl hg'))
      intro g' hg'
      have hg'' : g' ∈ g :: goalsOf rest := hg'
      rcases List.mem_cons.1 hg'' with rfl | hg''
      · exact flatProvable_of_expand Γ he hgs
      · exact h3 g' (List.mem_append.2 (Or.inr hg''))
    · /-- \emph{Reuse step} on the stack $g,s'$ with $g$ in the table: $g$ is provable by
      the hypothesis on the table, so $s'$ satisfies the invariant, and the induction
      hypothesis applies to the settled form of $s'$. -/
      have hst' : FlatProvable Γ g → MarkersOK (FlatProvable Γ) rest := hst
      have hgP : FlatProvable Γ g := hm g hg
      obtain ⟨h1, h2⟩ := markersOK_settle _ rest m (hst' hgP) hm
      have h3 := ih h1 h2 hr
      rw [goalsOf_settle] at h3
      intro g' hg'
      have hg'' : g' ∈ g :: goalsOf rest := hg'
      rcases List.mem_cons.1 hg'' with rfl | hg''
      · exact hgP
      · exact h3 g' hg''

@[blueprint "thm:memo-conservative"
  (statement := /-- \emph{Unfolding soundness.} If the stack of goals $g_1,\dots,g_n$ can be
    proved in the memoized system starting from the empty memo table, then it can be proved
    in the flat system (possibly with a longer proof, obtained by replacing every reuse of a
    goal by a copy of its proof). The high-level layer adds no logical strength. -/)]
theorem flat_provable_of_memo_reach (Γ : GoalSystem G A) {t : ℕ} {gs : List G}
    (h : Γ.memo.Reach t (some (gs.map Item.goal, ∅))) :
    ∃ t', Γ.flat.Reach t' (some gs) := by
  /-- Step 1: the initial state satisfies the invariant: the stack has no marker and the
  memo table is empty. -/
  have hinv : MarkersOK (FlatProvable Γ) (gs.map Item.goal) := by
    have h0 := markersOK_map_goal_append (FlatProvable Γ) gs [] fun _ => trivial
    rwa [List.append_nil] at h0
  /-- Step 2: by the invariant lemma (induction on the length of the memoized proof), every
  goal $g_i$ is provable in the flat system. -/
  have hall : ∀ g ∈ goalsOf (gs.map Item.goal), FlatProvable Γ g :=
    forall_provable_of_memo_reach Γ hinv (fun g hg => absurd hg (Finset.notMem_empty g)) h
  rw [goalsOf_map_goal] at hall
  /-- Step 3: concatenate the flat proofs of $g_1,\dots,g_n$ by the frame lemma. -/
  exact flat_reach_of_forall_provable Γ gs hall

end General

section CutFamily

@[blueprint "lem:fm-cost-pos"
  (statement := /-- $\mathrm{cost}(\varphi)\ge 1$ for every formula $\varphi$. -/)]
theorem Fm.cost_pos (φ : Fm) : 0 < φ.cost := by
  cases φ with
  | chain i => exact Nat.succ_pos i
  | conj l r =>
    change 0 < 1 + l.cost + r.cost
    omega

@[blueprint "lem:cut-expand-unique"
  (statement := /-- \emph{Uniqueness of the backward step.} For every formula $\varphi$ of
    the cut-elimination example there is exactly one list of subgoals $\psi_1,\dots,\psi_k$
    produced by a valid action on $\varphi$, and
    $\mathrm{cost}(\varphi)=1+\sum_j\mathrm{cost}(\psi_j)$. -/)]
theorem cut_expand_unique (g : Fm) :
    ∃ sub : List Fm, (∃ a, cutSystem.expand g a = some sub) ∧
      (∀ a gs, cutSystem.expand g a = some gs → gs = sub) ∧
      g.cost = 1 + (sub.map Fm.cost).sum := by
  /-- Case analysis: $B_1$ is closed by the chain rule (no subgoal), $B_{i+1}$ is reduced
  to $B_i$ by the chain rule, $\varphi\wedge\psi$ is split into $\varphi,\psi$; the other
  action is invalid in each case. -/
  cases g with
  | chain i =>
    cases i with
    | zero =>
      refine ⟨[], ⟨CutAct.apply, rfl⟩, fun a gs he => ?_, rfl⟩
      cases a with
      | apply =>
        have he' : (some [] : Option (List Fm)) = some gs := he
        exact (Option.some.inj he').symm
      | split =>
        have he' : (none : Option (List Fm)) = some gs := he
        exact absurd he'.symm (Option.some_ne_none gs)
    | succ i =>
      refine ⟨[Fm.chain i], ⟨CutAct.apply, rfl⟩, fun a gs he => ?_, ?_⟩
      · cases a with
        | apply =>
          have he' : (some [Fm.chain i] : Option (List Fm)) = some gs := he
          exact (Option.some.inj he').symm
        | split =>
          have he' : (none : Option (List Fm)) = some gs := he
          exact absurd he'.symm (Option.some_ne_none gs)
      · change i + 1 + 1 = 1 + (i + 1 + 0)
        omega
  | conj l r =>
    refine ⟨[l, r], ⟨CutAct.split, rfl⟩, fun a gs he => ?_, ?_⟩
    · cases a with
      | apply =>
        have he' : (none : Option (List Fm)) = some gs := he
        exact absurd he'.symm (Option.some_ne_none gs)
      | split =>
        have he' : (some [l, r] : Option (List Fm)) = some gs := he
        exact (Option.some.inj he').symm
    · change 1 + l.cost + r.cost = 1 + (l.cost + (r.cost + 0))
      omega

@[blueprint "thm:cut-flat-reach"
  (statement := /-- \emph{Tree-like proofs of the cut family.} In the flat system of the
    cut-elimination example, a stack of goals $\varphi_1,\dots,\varphi_n$ can be proved within
    $t$ steps if and only if $\sum_i\mathrm{cost}(\varphi_i)\le t$: the backward proof is
    unique and repeated goals are proved repeatedly. -/)]
theorem cut_flat_reach_iff (t : ℕ) (gs : List Fm) :
    cutSystem.flat.Reach t (some gs) ↔ (gs.map Fm.cost).sum ≤ t := by
  /-- Induction on $t$, generalizing the stack. -/
  induction t generalizing gs with
  | zero =>
    /-- \emph{Budget $0$.} Both sides say that the stack is empty, because every cost is
    at least $1$. -/
    cases gs with
    | nil => exact ⟨fun _ => le_rfl, fun _ => (flat_solved_iff cutSystem []).2 rfl⟩
    | cons g rest =>
      constructor
      · intro h
        exact absurd ((flat_solved_iff cutSystem _).1 h) (List.cons_ne_nil g rest)
      · intro h
        have hpos := g.cost_pos
        rw [List.map_cons, List.sum_cons] at h
        omega
  | succ t ih =>
    cases gs with
    | nil =>
      exact ⟨fun _ => Nat.zero_le _, fun _ =>
        cutSystem.flat.reach_of_solved ((flat_solved_iff cutSystem []).2 rfl) _⟩
    | cons g rest =>
      /-- \emph{Budget $t+1$, stack $\varphi,s$.} Exactly one list of subgoals
      $\psi_1,\dots,\psi_k$ can be produced from $\varphi$, so the stack is provable within
      $t+1$ steps iff $\psi_1,\dots,\psi_k,s$ is provable within $t$ steps. -/
      obtain ⟨sub, ⟨a, ha⟩, huniq, hcost⟩ := cut_expand_unique g
      have hstep : cutSystem.flat.Reach (t + 1) (some (g :: rest)) ↔
          cutSystem.flat.Reach t (some (sub ++ rest)) := by
        rw [flat_reach_succ_cons]
        constructor
        · rintro ⟨a', gs', he, hr⟩
          rw [huniq a' gs' he] at hr
          exact hr
        · exact fun hr => ⟨a, sub, ha, hr⟩
      /-- By the induction hypothesis this means
      $\sum_j\mathrm{cost}(\psi_j)+\sum_{\chi\in s}\mathrm{cost}(\chi)\le t$, and
      $\mathrm{cost}(\varphi)=1+\sum_j\mathrm{cost}(\psi_j)$. -/
      rw [hstep, ih, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hcost]
      omega

@[blueprint "lem:cost-conj-pow"
  (statement := /-- $\mathrm{cost}(B^{(d)})=2^d\ell+2^d-1$ for a chain with $\ell$ links, i.e.\
    $\mathrm{cost}(B^{(d)})+1=2^d(\ell+1)$. This is the count $L_{\mathrm{flat}}$ of the
    paper's example. -/)]
theorem cost_conjPow (ℓ' d : ℕ) : (conjPow ℓ' d).cost + 1 = 2 ^ d * (ℓ' + 2) := by
  /-- Induction on $d$, with
  $\mathrm{cost}(B^{(d+1)})+1=2\,(\mathrm{cost}(B^{(d)})+1)$. -/
  induction d with
  | zero =>
    change ℓ' + 1 + 1 = 2 ^ 0 * (ℓ' + 2)
    rw [pow_zero, one_mul]
  | succ d ih =>
    have h : (conjPow ℓ' (d + 1)).cost =
        1 + (conjPow ℓ' d).cost + (conjPow ℓ' d).cost := rfl
    calc (conjPow ℓ' (d + 1)).cost + 1 = 2 * ((conjPow ℓ' d).cost + 1) := by
          rw [h]
          ring
      _ = 2 * (2 ^ d * (ℓ' + 2)) := by rw [ih]
      _ = 2 ^ (d + 1) * (ℓ' + 2) := by ring

@[blueprint "thm:cut-flat-lstar"
  (statement := /-- The shortest proof length of $B^{(d)}$ in the flat system is
    $L^*_{\mathrm{flat}}=2^d\ell+2^d-1$. -/)]
theorem cut_flat_lstar (ℓ' d : ℕ) :
    cutSystem.flat.Lstar (some [conjPow ℓ' d]) = ((2 ^ d * (ℓ' + 2) - 1 : ℕ) : ℕ∞) := by
  /-- Step 1: $2^d(\ell+1)-1=\mathrm{cost}(B^{(d)})$, and the one-goal stack $B^{(d)}$ is
  provable within $t$ steps iff $\mathrm{cost}(B^{(d)})\le t$. -/
  have hc : (conjPow ℓ' d).cost = 2 ^ d * (ℓ' + 2) - 1 :=
    Nat.eq_sub_of_add_eq (cost_conjPow ℓ' d)
  have hiff : ∀ t, cutSystem.flat.Reach t (some [conjPow ℓ' d]) ↔ (conjPow ℓ' d).cost ≤ t := by
    intro t
    rw [cut_flat_reach_iff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
  rw [← hc]
  /-- Step 2: $L^*$ is the infimum of the admissible budgets, i.e.\ of
  $\{t:\mathrm{cost}(B^{(d)})\le t\}$, which is $\mathrm{cost}(B^{(d)})$. -/
  unfold VerifierSystem.Lstar
  apply le_antisymm
  · exact iInf₂_le (conjPow ℓ' d).cost ((hiff _).2 le_rfl)
  · exact le_iInf fun t => le_iInf fun ht => Nat.cast_le.2 ((hiff t).1 ht)

@[blueprint "lem:cut-memo-reach-chain"
  (statement := /-- \emph{Proving a chain atom in the memoized system.} Let $s$ be a stack
    and $t$ a budget such that for every memo table $m'$ containing $B_{i+1}$ the settled
    form of $(s,m')$ can be proved within $t$ steps. Then for every memo table $m$ the state
    with stack $B_{i+1},s$ and table $m$ can be proved within $i+1+t$ steps. -/)]
theorem cut_memo_reach_chain (i t : ℕ) (rest : List (Item Fm)) (m : Finset Fm)
    (h : ∀ m' : Finset Fm, Fm.chain i ∈ m' → cutSystem.memo.Reach t (some (settle rest m'))) :
    cutSystem.memo.Reach (i + 1 + t) (some (Item.goal (Fm.chain i) :: rest, m)) := by
  /-- Induction on $i$, generalizing the stack and the table. For $i=0$ the chain rule
  closes the goal, and its marker is settled into the table. For $i+1$ the chain rule
  replaces the goal by $B_{i+1}$ above the marker of $B_{i+2}$; when $B_{i+1}$ has been
  proved, this marker is at the top and is settled into the table. -/
  induction i generalizing t rest m with
  | zero =>
    have h1 : cutSystem.memo.Reach (t + 1) (some (Item.goal (Fm.chain 0) :: rest, m)) :=
      memo_reach_of_expand cutSystem (g := Fm.chain 0) (a := CutAct.apply) (gs := [])
        (rest := rest) (m := m) rfl (h (insert (Fm.chain 0) m) (Finset.mem_insert_self _ _))
    rw [show 0 + 1 + t = t + 1 by omega]
    exact h1
  | succ i ih =>
    have h2 : cutSystem.memo.Reach (i + 1 + t)
        (some (Item.goal (Fm.chain i) :: Item.done (Fm.chain (i + 1)) :: rest, m)) :=
      ih t (Item.done (Fm.chain (i + 1)) :: rest) m fun m' _ =>
        h (insert (Fm.chain (i + 1)) m') (Finset.mem_insert_self _ _)
    have h1 : cutSystem.memo.Reach (i + 1 + t + 1)
        (some (Item.goal (Fm.chain (i + 1)) :: rest, m)) :=
      memo_reach_of_expand cutSystem (g := Fm.chain (i + 1)) (a := CutAct.apply)
        (gs := [Fm.chain i]) (rest := rest) (m := m) rfl h2
    rw [show i + 1 + 1 + t = i + 1 + t + 1 by omega]
    exact h1

@[blueprint "lem:cut-memo-reach-conj-pow"
  (statement := /-- \emph{Proving $B^{(d)}$ in the memoized system, in a context.} Let $s$
    be a stack and $t$ a budget such that for every memo table $m'$ containing $B^{(d)}$ the
    settled form of $(s,m')$ can be proved within $t$ steps. Then for every memo table $m$
    the state with stack $B^{(d)},s$ and table $m$ can be proved within $\ell+2d+t$
    steps. -/)]
theorem cut_memo_reach_conjPow (ℓ' d t : ℕ) (rest : List (Item Fm)) (m : Finset Fm)
    (h : ∀ m' : Finset Fm, conjPow ℓ' d ∈ m' →
      cutSystem.memo.Reach t (some (settle rest m'))) :
    cutSystem.memo.Reach (ℓ' + 1 + 2 * d + t)
      (some (Item.goal (conjPow ℓ' d) :: rest, m)) := by
  /-- Induction on $d$, generalizing the budget, the stack and the table. The case $d=0$
  is the lemma on chain atoms. -/
  induction d generalizing t rest m with
  | zero => exact cut_memo_reach_chain ℓ' t rest m h
  | succ d ih =>
    /-- \emph{Level $d+1$.} After the first component $X=B^{(d)}$ has been proved, the
    stack is $X,\mathrm{done}(X\wedge X),s$ and $X$ is in the table: one reuse step
    discharges $X$, and the marker of $X\wedge X$ is settled into the table. -/
    have h3 : ∀ m' : Finset Fm, conjPow ℓ' d ∈ m' →
        cutSystem.memo.Reach (t + 1) (some (settle
          (Item.goal (conjPow ℓ' d) :: Item.done (conjPow ℓ' (d + 1)) :: rest) m')) := by
      intro m' hm'
      exact memo_reach_of_reuse cutSystem (g := conjPow ℓ' d)
        (rest := Item.done (conjPow ℓ' (d + 1)) :: rest) (m := m') hm'
        (h (insert (conjPow ℓ' (d + 1)) m') (Finset.mem_insert_self _ _))
    /-- By the induction hypothesis the first component is proved within $\ell+2d$
    steps. -/
    have h2 : cutSystem.memo.Reach (ℓ' + 1 + 2 * d + (t + 1))
        (some (Item.goal (conjPow ℓ' d) :: Item.goal (conjPow ℓ' d) ::
          Item.done (conjPow ℓ' (d + 1)) :: rest, m)) :=
      ih (t + 1) (Item.goal (conjPow ℓ' d) :: Item.done (conjPow ℓ' (d + 1)) :: rest) m h3
    /-- One more step splits the conjunction $X\wedge X$ into $X,X$. -/
    have h1 : cutSystem.memo.Reach (ℓ' + 1 + 2 * d + (t + 1) + 1)
        (some (Item.goal (conjPow ℓ' (d + 1)) :: rest, m)) :=
      memo_reach_of_expand cutSystem (g := conjPow ℓ' (d + 1)) (a := CutAct.split)
        (gs := [conjPow ℓ' d, conjPow ℓ' d]) (rest := rest) (m := m) rfl h2
    rw [show ℓ' + 1 + 2 * (d + 1) + t = ℓ' + 1 + 2 * d + (t + 1) + 1 by omega]
    exact h1

@[blueprint "thm:cut-memo-reach"
  (statement := /-- \emph{DAG-like proofs of the cut family.} In the memoized system the goal
    $B^{(d)}$ has a proof with $\ell+2d$ steps: prove $B$ once ($\ell$ steps) and, at each of
    the $d$ levels, split the conjunction, prove its first component and reuse it for the
    second. This is $L_{\mathrm{lo}}+L_{\mathrm{hi}}$ of the paper's example up to the
    counting convention. -/)]
theorem cut_memo_reach (ℓ' d : ℕ) :
    cutSystem.memo.Reach (ℓ' + 1 + 2 * d) (some ([Item.goal (conjPow ℓ' d)], ∅)) := by
  /-- Apply the lemma on $B^{(d)}$ in a context to the empty stack and the budget $0$: the
  settled form of the empty stack is solved. -/
  have h := cut_memo_reach_conjPow ℓ' d 0 [] ∅ fun m' _ =>
    (memo_solved_iff cutSystem [] m').2 rfl
  exact h

@[blueprint "thm:budget-separation"
  (statement := /-- \emph{Budget separation.} Let $\ell+2d\le T<2^d\ell+2^d-1$. Then in the
    flat system no policy proves $B^{(d)}$ within the budget $T$:
    $V_T^\pi=0$ for every deterministic policy $\pi$ and $V_T^*=0$, whereas in the memoized
    system $V_T^*=1$. The lower bound holds for every flat prover, however it was trained
    and whatever it shares internally, because it only counts verifier calls. -/)]
theorem budget_separation (ℓ' d T : ℕ) (hlo : ℓ' + 1 + 2 * d ≤ T)
    (hhi : T + 1 < 2 ^ d * (ℓ' + 2)) :
    (∀ π : ℕ → Option (List Fm) → CutAct, cutSystem.flat.Vpi π T (some [conjPow ℓ' d]) = 0) ∧
      cutSystem.flat.Vstar T (some [conjPow ℓ' d]) = 0 ∧
      cutSystem.memo.Vstar T (some ([Item.goal (conjPow ℓ' d)], ∅)) = 1 := by
  /-- Step 1: $B^{(d)}$ is not provable within $T$ steps in the flat system, because its
  flat proofs have at least $\mathrm{cost}(B^{(d)})=2^d(\ell+1)-1>T$ steps. -/
  have hnot : ¬ cutSystem.flat.Reach T (some [conjPow ℓ' d]) := by
    rw [cut_flat_reach_iff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    have hc := cost_conjPow ℓ' d
    omega
  /-- Step 2: hence $V_T^*=0$ in the flat system, and $0\le V_T^\pi\le V_T^*=0$ for every
  policy $\pi$. -/
  have hV : cutSystem.flat.Vstar T (some [conjPow ℓ' d]) = 0 :=
    cutSystem.flat.vstar_of_not_reach hnot
  refine ⟨fun π => ?_, hV, ?_⟩
  · have hle := cutSystem.flat.vpi_le_vstar π T (some [conjPow ℓ' d])
    rw [hV] at hle
    exact le_antisymm hle (cutSystem.flat.vpi_nonneg π T _)
  · /-- Step 3: the memoized system has a proof with $\ell+2d\le T$ steps, so
    $V_T^*=1$ there. -/
    exact cutSystem.memo.vstar_of_reach (cutSystem.memo.reach_mono hlo (cut_memo_reach ℓ' d))

@[blueprint "thm:length-ratio"
  (statement := /-- The ratio of the two proof lengths is exponential in the depth:
    $L^*_{\mathrm{flat}}+1=2^d(\ell+1)$ while the memoized proof has $\ell+2d$ steps, so
    $L^*_{\mathrm{flat}}\ge 2^d$ for every $\ell\ge 1$ and the window of budgets of the
    separation is nonempty as soon as $\ell+2d+1<2^d(\ell+1)$, e.g.\ for all $d\ge 2$. -/)]
theorem budget_window_nonempty (ℓ' d : ℕ) (hd : 2 ≤ d) :
    ℓ' + 1 + 2 * d + 1 < 2 ^ d * (ℓ' + 2) := by
  /-- Write $d=2+k$, so that $2^d=4\cdot 2^k$ with $2^k\ge k+1$. Then
  $2^d(\ell'+2)\ge 4\ell'+8(k+1)>\ell'+2(2+k)+2$. -/
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have h4 : 2 ^ (2 + k) = 4 * 2 ^ k := by
    rw [pow_add]
    norm_num
  have h1 : ℓ' ≤ 2 ^ k * ℓ' := Nat.le_mul_of_pos_left ℓ' (Nat.pos_of_ne_zero (by positivity))
  rw [h4]
  nlinarith [hk, h1]

end CutFamily

end LeanStatProve.Hier
