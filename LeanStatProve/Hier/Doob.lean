import LeanStatProve.Hier.Setting.Doob

/-!
# Success-conditioned teacher kernels: the Doob transform

Theorems of the appendix *Success-Conditioned Teacher Kernels* of the paper. A base teacher
`q0` is rolled out in a verifier system with a finite action type; the rollout stops when it
reaches a solved state. `h r x = successToGo S q0 r x` is the probability of success within
`r` steps and `q* = doobTeacher S q0` is the Doob-transformed teacher.

* `successToGo_bounds`: `0 ≤ h r x ≤ 1`, `h` is monotone in `r`, and `h r x = 1` on the
  solved set.
* `doobTeacher_isPMF`: `q* (r + 1) x` is a probability vector when `x` is unsolved and
  `h (r + 1) x > 0`; `doobTeacher_support`: it only moves to states from which success is
  still possible.
* `doob_pathProb_eq` (telescoping): on every first-hit path the probability under `q*` is
  the base probability divided by `h r x`.
* `successToGo_eq_sum_firstHitPaths`: `h r x` is the total base probability of the first-hit
  paths; `successToGo_eq_sum_rolloutProb`: `h r x` is the probability that the base rollout
  of length `r` that is not stopped visits the solved set.
* `doob_conditional_law`: the rollout of `q*` samples from the base rollout law conditioned
  on success within the horizon; `doob_pathProb_eq_zero_of_not_solved`: it gives
  probability `0` to every failing trajectory.
* `exists_doobTeacher_time_dependent`: the kernel `q* r x` depends on the remaining horizon
  `r` in general.
-/

namespace LeanStatProve.Hier

variable {X A : Type*}

/-! ### Equation lemmas -/

section Equations

variable [Fintype A] (S : VerifierSystem X A) {q0 : X → A → ℝ}

@[blueprint "lem:doob-h-solved"
  (statement := /-- $h_r(x)=1$ for every $r\ge 0$ and every solved state
    $x\in\mathsf G$. -/)]
theorem successToGo_of_solved {x : X} (hx : x ∈ S.solved) (r : ℕ) :
    successToGo S q0 r x = 1 := by
  cases r <;> simp [successToGo, hx]

@[blueprint "lem:doob-h-zero"
  (statement := /-- $h_0(x)=0$ for $x\notin\mathsf G$. -/)]
theorem successToGo_zero_of_not_solved {x : X} (hx : x ∉ S.solved) :
    successToGo S q0 0 x = 0 := by
  simp [successToGo, hx]

@[blueprint "lem:doob-h-succ"
  (statement := /-- The recursion of the success-to-go function:
    $h_{r+1}(x)=\sum_{a}q^0(a\mid x)\,h_r(F(x,a))$ for $x\notin\mathsf G$. -/)]
theorem successToGo_succ_of_not_solved {x : X} (hx : x ∉ S.solved) (r : ℕ) :
    successToGo S q0 (r + 1) x = ∑ a, q0 x a * successToGo S q0 r (S.step x a) := by
  rw [successToGo, ite_eq_right hx]

@[blueprint "lem:doob-teacher-succ"
  (statement := /-- $q^\star_{r+1}(a\mid x)=q^0(a\mid x)\,h_r(F(x,a))/h_{r+1}(x)$. -/)]
theorem doobTeacher_succ (q0 : X → A → ℝ) (r : ℕ) (x : X) (a : A) :
    doobTeacher S q0 (r + 1) x a
      = q0 x a * successToGo S q0 r (S.step x a) / successToGo S q0 (r + 1) x := by
  rw [doobTeacher, Nat.add_sub_cancel]

end Equations

section PathEquations

variable (S : VerifierSystem X A) (q : ℕ → X → A → ℝ)

@[blueprint "lem:path-prob-nil"
  (statement := /-- $P^q_r(x;\varepsilon)=1$. -/)]
theorem pathProb_nil (r : ℕ) (x : X) : pathProb S q r x [] = 1 := by
  simp [pathProb]

@[blueprint "lem:path-prob-zero-cons"
  (statement := /-- $P^q_0(x;a\,w)=0$: no action is played when no step remains. -/)]
theorem pathProb_zero_cons (x : X) (a : A) (as : List A) : pathProb S q 0 x (a :: as) = 0 := by
  simp [pathProb]

@[blueprint "lem:path-prob-solved-cons"
  (statement := /-- $P^q_{r+1}(x;a\,w)=0$ for $x\in\mathsf G$: the rollout stops at solved
    states. -/)]
theorem pathProb_succ_cons_of_solved (r : ℕ) {x : X} (hx : x ∈ S.solved) (a : A)
    (as : List A) : pathProb S q (r + 1) x (a :: as) = 0 := by
  rw [pathProb, ite_eq_left hx]

@[blueprint "lem:path-prob-succ-cons"
  (statement := /-- $P^q_{r+1}(x;a\,w)=q_{r+1}(a\mid x)\,P^q_r(F(x,a);w)$ for
    $x\notin\mathsf G$. -/)]
theorem pathProb_succ_cons (r : ℕ) {x : X} (hx : x ∉ S.solved) (a : A) (as : List A) :
    pathProb S q (r + 1) x (a :: as) = q (r + 1) x a * pathProb S q r (S.step x a) as := by
  rw [pathProb, ite_eq_right hx]

@[blueprint "lem:path-prob-nonneg"
  (statement := /-- If $q_r(a\mid x)\ge 0$ for all $r,x,a$ then $P^q_r(x;w)\ge 0$. -/)]
theorem pathProb_nonneg {q : ℕ → X → A → ℝ} (hq : ∀ r x a, 0 ≤ q r x a) (r : ℕ) (x : X)
    (as : List A) : 0 ≤ pathProb S q r x as := by
  induction as generalizing r x with
  | nil =>
    rw [pathProb_nil]
    exact zero_le_one
  | cons a as ih =>
    cases r with
    | zero => exact (pathProb_zero_cons S q x a as).ge
    | succ r =>
      by_cases hx : x ∈ S.solved
      · exact (pathProb_succ_cons_of_solved S q r hx a as).ge
      · rw [pathProb_succ_cons S q r hx]
        exact mul_nonneg (hq _ _ _) (ih _ _)

@[blueprint "lem:first-hit-nil"
  (statement := /-- The empty sequence is a first-hit path from $x$ (with any horizon) if and
    only if $x\in\mathsf G$. -/)]
theorem isFirstHit_nil (r : ℕ) (x : X) : IsFirstHit S r x [] ↔ x ∈ S.solved := by
  constructor
  · intro h
    exact h.2.1
  · intro hx
    exact ⟨Nat.zero_le _, hx, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

@[blueprint "lem:first-hit-zero-cons"
  (statement := /-- A nonempty sequence is not a first-hit path with horizon $0$. -/)]
theorem not_isFirstHit_zero_cons (x : X) (a : A) (as : List A) :
    ¬ IsFirstHit S 0 x (a :: as) := by
  intro h
  exact absurd h.1 (by simp)

@[blueprint "lem:first-hit-succ-cons"
  (statement := /-- $a\,w$ is a first-hit path from $x$ with horizon $r+1$ if and only if
    $x\notin\mathsf G$ and $w$ is a first-hit path from $F(x,a)$ with horizon $r$. -/)]
theorem isFirstHit_succ_cons (r : ℕ) (x : X) (a : A) (as : List A) :
    IsFirstHit S (r + 1) x (a :: as) ↔ x ∉ S.solved ∧ IsFirstHit S r (S.step x a) as := by
  constructor
  · rintro ⟨hlen, hend, hpre⟩
    refine ⟨hpre 0 (by simp), by simpa using hlen, hend, fun i hi => ?_⟩
    exact hpre (i + 1) (by simpa using hi)
  · rintro ⟨hx, hlen, hend, hpre⟩
    refine ⟨by simpa using hlen, hend, fun i hi => ?_⟩
    cases i with
    | zero => exact hx
    | succ i => exact hpre i (by simpa using hi)

end PathEquations

/-! ### The success-to-go function and the Doob-transformed teacher -/

section Teacher

variable [Fintype A] (S : VerifierSystem X A) {q0 : X → A → ℝ}

@[blueprint "lem:doob-h-nonneg"
  (statement := /-- $h_r(x)\ge 0$. -/)]
theorem successToGo_nonneg (hq : ∀ x, IsPMF (q0 x)) (r : ℕ) (x : X) :
    0 ≤ successToGo S q0 r x := by
  induction r generalizing x with
  | zero =>
    by_cases hx : x ∈ S.solved
    · rw [successToGo_of_solved S hx]
      exact zero_le_one
    · exact (successToGo_zero_of_not_solved S hx).ge
  | succ r ih =>
    by_cases hx : x ∈ S.solved
    · rw [successToGo_of_solved S hx]
      exact zero_le_one
    · rw [successToGo_succ_of_not_solved S hx]
      exact Finset.sum_nonneg fun a _ => mul_nonneg ((hq x).nonneg a) (ih _)

@[blueprint "lem:doob-h-le-one"
  (statement := /-- $h_r(x)\le 1$. -/)]
theorem successToGo_le_one (hq : ∀ x, IsPMF (q0 x)) (r : ℕ) (x : X) :
    successToGo S q0 r x ≤ 1 := by
  induction r generalizing x with
  | zero =>
    by_cases hx : x ∈ S.solved
    · exact (successToGo_of_solved S hx 0).le
    · rw [successToGo_zero_of_not_solved S hx]
      exact zero_le_one
  | succ r ih =>
    by_cases hx : x ∈ S.solved
    · exact (successToGo_of_solved S hx (r + 1)).le
    · rw [successToGo_succ_of_not_solved S hx]
      calc ∑ a, q0 x a * successToGo S q0 r (S.step x a)
          ≤ ∑ a, q0 x a * 1 := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (ih _) ((hq x).nonneg a)
        _ = 1 := by
            simp only [mul_one]
            exact (hq x).sum_eq_one

@[blueprint "lem:doob-h-le-succ"
  (statement := /-- $h_r(x)\le h_{r+1}(x)$. -/)]
theorem successToGo_le_succ (hq : ∀ x, IsPMF (q0 x)) (r : ℕ) (x : X) :
    successToGo S q0 r x ≤ successToGo S q0 (r + 1) x := by
  induction r generalizing x with
  | zero =>
    by_cases hx : x ∈ S.solved
    · exact ((successToGo_of_solved S hx 0).trans (successToGo_of_solved S hx 1).symm).le
    · rw [successToGo_zero_of_not_solved S hx]
      exact successToGo_nonneg S hq _ _
  | succ r ih =>
    by_cases hx : x ∈ S.solved
    · exact ((successToGo_of_solved S hx (r + 1)).trans
        (successToGo_of_solved S hx (r + 1 + 1)).symm).le
    · rw [successToGo_succ_of_not_solved S hx r, successToGo_succ_of_not_solved S hx (r + 1)]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih _) ((hq x).nonneg a)

@[blueprint "lem:doob-h-mono"
  (statement := /-- The success-to-go function is monotone in the horizon:
    $h_r(x)\le h_{r'}(x)$ for $r\le r'$. -/)]
theorem successToGo_mono (hq : ∀ x, IsPMF (q0 x)) {r r' : ℕ} (h : r ≤ r') (x : X) :
    successToGo S q0 r x ≤ successToGo S q0 r' x :=
  monotone_nat_of_le_succ (f := fun r => successToGo S q0 r x)
    (fun r => successToGo_le_succ S hq r x) h

@[blueprint "lem:doob-h-bounds"
  (statement := /-- \emph{Elementary properties of the success-to-go function.} For a base
    teacher $q^0$ (a probability vector $q^0(\cdot\mid x)$ at every state), every horizon $r$
    and every state $x$: $0\le h_r(x)\le 1$; $h_r(x)\le h_{r'}(x)$ for $r\le r'$; and
    $h_r(x)=1$ if $x\in\mathsf G$. -/)]
theorem successToGo_bounds (hq : ∀ x, IsPMF (q0 x)) (r : ℕ) (x : X) :
    0 ≤ successToGo S q0 r x ∧ successToGo S q0 r x ≤ 1 ∧
      (∀ r', r ≤ r' → successToGo S q0 r x ≤ successToGo S q0 r' x) ∧
      (x ∈ S.solved → successToGo S q0 r x = 1) :=
  ⟨successToGo_nonneg S hq r x, successToGo_le_one S hq r x,
    fun _ h => successToGo_mono S hq h x, fun hx => successToGo_of_solved S hx r⟩

@[blueprint "lem:doob-pmf"
  (statement := /-- For $x\notin\mathsf G$ with $h_{r+1}(x)>0$, the Doob-transformed teacher
    $q^\star_{r+1}(\cdot\mid x)$ is a probability vector. -/)]
theorem doobTeacher_isPMF (hq : ∀ x, IsPMF (q0 x)) {r : ℕ} {x : X} (hx : x ∉ S.solved)
    (hpos : 0 < successToGo S q0 (r + 1) x) : IsPMF (doobTeacher S q0 (r + 1) x) := by
  refine ⟨fun a => ?_, ?_⟩
  · /-- Nonnegativity: $q^0(a\mid x)\ge 0$, $h_r(F(x,a))\ge 0$ and $h_{r+1}(x)>0$. -/
    rw [doobTeacher_succ]
    exact div_nonneg (mul_nonneg ((hq x).nonneg a) (successToGo_nonneg S hq _ _)) hpos.le
  · /-- Normalization: by the recursion of $h$,
    $\sum_a q^0(a\mid x)h_r(F(x,a))=h_{r+1}(x)$ for $x\notin\mathsf G$. -/
    simp only [doobTeacher_succ]
    rw [← Finset.sum_div, ← successToGo_succ_of_not_solved S hx]
    exact div_self hpos.ne'

@[blueprint "lem:doob-support"
  (statement := /-- The Doob-transformed teacher only moves to states from which success is
    still possible: if $q^\star_{r+1}(a\mid x)>0$ then $h_r(F(x,a))>0$. -/)]
theorem doobTeacher_support (hq : ∀ x, IsPMF (q0 x)) {r : ℕ} {x : X} {a : A}
    (h : 0 < doobTeacher S q0 (r + 1) x a) : 0 < successToGo S q0 r (S.step x a) := by
  refine lt_of_le_of_ne (successToGo_nonneg S hq _ _) fun h0 => ?_
  rw [doobTeacher_succ, ← h0, mul_zero, zero_div] at h
  exact lt_irrefl _ h

end Teacher

/-! ### Telescoping along first-hit paths -/

section Telescoping

variable [Fintype A] (S : VerifierSystem X A) {q0 : X → A → ℝ}

@[blueprint "lem:doob-path-le-h"
  (statement := /-- For a first-hit path $w$ from $x$ with horizon $r$, the base path
    probability is at most the success-to-go: $P^{q^0}_r(x;w)\le h_r(x)$. In particular a
    first-hit path of positive base probability forces $h_r(x)>0$. -/)]
theorem pathProb_base_le_successToGo (hq : ∀ x, IsPMF (q0 x)) {r : ℕ} {x : X} {as : List A}
    (h : IsFirstHit S r x as) : pathProb S (fun _ => q0) r x as ≤ successToGo S q0 r x := by
  induction as generalizing r x with
  | nil =>
    /-- The empty path: $x\in\mathsf G$, so both sides are $1$. -/
    rw [pathProb_nil, successToGo_of_solved S ((isFirstHit_nil S r x).1 h)]
  | cons a as ih =>
    cases r with
    | zero => exact absurd h (not_isFirstHit_zero_cons S x a as)
    | succ r =>
      /-- A path $a\,w$: $x\notin\mathsf G$, $w$ is a first-hit path from $F(x,a)$, and
      $q^0(a\mid x)P^{q^0}_r(F(x,a);w)\le q^0(a\mid x)h_r(F(x,a))
        \le\sum_b q^0(b\mid x)h_r(F(x,b))=h_{r+1}(x)$. -/
      obtain ⟨hx, h'⟩ := (isFirstHit_succ_cons S r x a as).1 h
      rw [pathProb_succ_cons S _ r hx, successToGo_succ_of_not_solved S hx]
      calc q0 x a * pathProb S (fun _ => q0) r (S.step x a) as
          ≤ q0 x a * successToGo S q0 r (S.step x a) :=
            mul_le_mul_of_nonneg_left (ih h') ((hq x).nonneg a)
        _ ≤ ∑ b, q0 x b * successToGo S q0 r (S.step x b) :=
            Finset.single_le_sum (f := fun b => q0 x b * successToGo S q0 r (S.step x b))
              (fun b _ => mul_nonneg ((hq x).nonneg b) (successToGo_nonneg S hq _ _))
              (Finset.mem_univ a)

@[blueprint "prop:doob-conditional-sampling"
  (statement := /-- \emph{Exact conditional sampling (telescoping).} Let $q^0$ be a base
    teacher, $r$ a horizon and $x$ a state with $h_r(x)>0$. For every first-hit path $w$ from
    $x$ with horizon $r$, the probability of $w$ under the rollout of the Doob-transformed
    teacher $A_t\sim q^\star_{r-t}(\cdot\mid S_t)$, $S_{t+1}=F(S_t,A_t)$, is the base
    probability divided by the probability of success:
    \[
      P^{q^\star}_r(x;w)=\frac{P^{q^0}_r(x;w)}{h_r(x)}.
    \] -/)]
theorem doob_pathProb_eq (hq : ∀ x, IsPMF (q0 x)) {r : ℕ} {x : X} {as : List A}
    (h : IsFirstHit S r x as) (hpos : 0 < successToGo S q0 r x) :
    pathProb S (doobTeacher S q0) r x as
      = pathProb S (fun _ => q0) r x as / successToGo S q0 r x := by
  induction as generalizing r x with
  | nil =>
    /-- Step 1 (end of the path). For the empty path, $x\in\mathsf G$, hence $h_r(x)=1$ and
    both path probabilities are $1$. -/
    rw [pathProb_nil, pathProb_nil, successToGo_of_solved S ((isFirstHit_nil S r x).1 h),
      div_one]
  | cons a as ih =>
    cases r with
    | zero => exact absurd h (not_isFirstHit_zero_cons S x a as)
    | succ r =>
      /-- Step 2 (one step). For a path $a\,w$ we have $x\notin\mathsf G$ and $w$ is a
      first-hit path from $y=F(x,a)$ with horizon $r$; the first factor of the transformed
      path probability is $q^0(a\mid x)\,h_r(y)/h_{r+1}(x)$. -/
      obtain ⟨hx, h'⟩ := (isFirstHit_succ_cons S r x a as).1 h
      rw [pathProb_succ_cons S _ r hx, pathProb_succ_cons S _ r hx, doobTeacher_succ]
      rcases (successToGo_nonneg S hq r (S.step x a)).eq_or_lt with h0 | hpos'
      · /-- Step 3 (degenerate case). If $h_r(y)=0$ then the first factor vanishes, and
        $0\le P^{q^0}_r(y;w)\le h_r(y)=0$, so both sides are $0$. -/
        have hle := pathProb_base_le_successToGo S hq h'
        have hge := pathProb_nonneg S (q := fun _ => q0) (fun _ y b => (hq y).nonneg b) r
          (S.step x a) as
        have hz : pathProb S (fun _ => q0) r (S.step x a) as = 0 :=
          le_antisymm (hle.trans_eq h0.symm) hge
        rw [hz, ← h0]
        simp
      · /-- Step 4 (telescoping). If $h_r(y)>0$, the induction hypothesis gives
        $P^{q^\star}_r(y;w)=P^{q^0}_r(y;w)/h_r(y)$, and the factor $h_r(y)$ cancels:
        $\frac{q^0(a\mid x)h_r(y)}{h_{r+1}(x)}\cdot\frac{P^{q^0}_r(y;w)}{h_r(y)}
          =\frac{q^0(a\mid x)P^{q^0}_r(y;w)}{h_{r+1}(x)}$. -/
        rw [ih h' hpos', div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ hpos'.ne']

@[blueprint "lem:doob-fail-zero"
  (statement := /-- \emph{No mass on failing trajectories.} Let $r\ge 1$ and let $w$ be a
    sequence of exactly $r$ actions whose final state $F^*(x,w)$ is not solved. Then
    $P^{q^\star}_r(x;w)=0$: the rollout of the Doob-transformed teacher never exhausts the
    horizon without success. -/)]
theorem doob_pathProb_eq_zero_of_not_solved {r : ℕ} {x : X} {as : List A}
    (hlen : as.length = r) (hr : 0 < r) (hend : S.run x as ∉ S.solved) :
    pathProb S (doobTeacher S q0) r x as = 0 := by
  induction as generalizing r x with
  | nil =>
    rw [List.length_nil] at hlen
    exact absurd hr (hlen ▸ lt_irrefl 0)
  | cons a as ih =>
    cases r with
    | zero => exact absurd hr (lt_irrefl 0)
    | succ r =>
      by_cases hx : x ∈ S.solved
      · /-- If $x\in\mathsf G$ the rollout has stopped and plays no action. -/
        exact pathProb_succ_cons_of_solved S _ r hx a as
      · rw [pathProb_succ_cons S _ r hx]
        have hlen' : as.length = r := by simpa using hlen
        rcases Nat.eq_zero_or_pos r with h0 | hr'
        · /-- Last step: the next state $F(x,a)$ is not solved, so
          $h_0(F(x,a))=0$ and $q^\star_1(a\mid x)=0$. -/
          subst h0
          have has : as = [] := List.eq_nil_of_length_eq_zero hlen'
          subst has
          have hy : S.step x a ∉ S.solved := hend
          rw [doobTeacher_succ, successToGo_zero_of_not_solved S hy, mul_zero, zero_div,
            zero_mul]
        · /-- Earlier steps: the remaining path has probability $0$ by induction. -/
          rw [ih (x := S.step x a) hlen' hr' hend, mul_zero]

end Telescoping

/-! ### The finite set of first-hit paths and the total probability of success -/

section Total

variable [Fintype A] [DecidableEq A] (S : VerifierSystem X A) {q0 : X → A → ℝ}

@[blueprint "lem:first-hit-paths-solved"
  (statement := /-- $\mathcal P_r(x)=\{\varepsilon\}$ for $x\in\mathsf G$. -/)]
theorem firstHitPaths_of_solved {x : X} (hx : x ∈ S.solved) (r : ℕ) :
    firstHitPaths S r x = {[]} := by
  cases r <;> simp [firstHitPaths, hx]

@[blueprint "lem:first-hit-paths-zero"
  (statement := /-- $\mathcal P_0(x)=\emptyset$ for $x\notin\mathsf G$. -/)]
theorem firstHitPaths_zero_of_not_solved {x : X} (hx : x ∉ S.solved) :
    firstHitPaths S 0 x = ∅ := by
  simp [firstHitPaths, hx]

@[blueprint "lem:first-hit-paths-succ"
  (statement := /-- $\mathcal P_{r+1}(x)=\bigcup_{a\in\mathcal A}
    \{a\,w: w\in\mathcal P_r(F(x,a))\}$ for $x\notin\mathsf G$. -/)]
theorem firstHitPaths_succ_of_not_solved {x : X} (hx : x ∉ S.solved) (r : ℕ) :
    firstHitPaths S (r + 1) x
      = Finset.univ.biUnion fun a => (firstHitPaths S r (S.step x a)).image (List.cons a) := by
  rw [firstHitPaths, ite_eq_right hx]

@[blueprint "lem:mem-first-hit-paths"
  (statement := /-- $w\in\mathcal P_r(x)$ if and only if $w$ is a first-hit path from $x$
    with horizon $r$. In particular the set of first-hit paths is finite. -/)]
theorem mem_firstHitPaths (r : ℕ) (x : X) (as : List A) :
    as ∈ firstHitPaths S r x ↔ IsFirstHit S r x as := by
  induction r generalizing x as with
  | zero =>
    by_cases hx : x ∈ S.solved
    · rw [firstHitPaths_of_solved S hx, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact (isFirstHit_nil S 0 x).2 hx
      · intro h
        cases as with
        | nil => rfl
        | cons a as => exact absurd h (not_isFirstHit_zero_cons S x a as)
    · rw [firstHitPaths_zero_of_not_solved S hx]
      constructor
      · intro h
        exact absurd h (by simp)
      · intro h
        cases as with
        | nil => exact absurd ((isFirstHit_nil S 0 x).1 h) hx
        | cons a as => exact absurd h (not_isFirstHit_zero_cons S x a as)
  | succ r ih =>
    by_cases hx : x ∈ S.solved
    · rw [firstHitPaths_of_solved S hx, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact (isFirstHit_nil S (r + 1) x).2 hx
      · intro h
        cases as with
        | nil => rfl
        | cons a as => exact absurd hx ((isFirstHit_succ_cons S r x a as).1 h).1
    · rw [firstHitPaths_succ_of_not_solved S hx]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨a, as', has', rfl⟩
        exact (isFirstHit_succ_cons S r x a as').2 ⟨hx, (ih _ _).1 has'⟩
      · intro h
        cases as with
        | nil => exact absurd ((isFirstHit_nil S (r + 1) x).1 h) hx
        | cons a as =>
          exact ⟨a, as, (ih _ _).2 ((isFirstHit_succ_cons S r x a as).1 h).2, rfl⟩

@[blueprint "lem:doob-total"
  (statement := /-- \emph{Normalization.} The success-to-go is the total base probability of
    the first-hit paths:
    \[
      h_r(x)=\sum_{w\in\mathcal P_r(x)}P^{q^0}_r(x;w),
    \]
    i.e.\ $h_r(x)=\mathbb P_x^{q^0}(\exists t\le r:\ S_t\in\mathsf G)$ for the stopped base
    rollout. -/)]
theorem successToGo_eq_sum_firstHitPaths (q0 : X → A → ℝ) (r : ℕ) (x : X) :
    successToGo S q0 r x = ∑ as ∈ firstHitPaths S r x, pathProb S (fun _ => q0) r x as := by
  induction r generalizing x with
  | zero =>
    by_cases hx : x ∈ S.solved
    · rw [successToGo_of_solved S hx, firstHitPaths_of_solved S hx, Finset.sum_singleton,
        pathProb_nil]
    · rw [successToGo_zero_of_not_solved S hx, firstHitPaths_zero_of_not_solved S hx,
        Finset.sum_empty]
  | succ r ih =>
    by_cases hx : x ∈ S.solved
    · rw [successToGo_of_solved S hx, firstHitPaths_of_solved S hx, Finset.sum_singleton,
        pathProb_nil]
    · /-- For $x\notin\mathsf G$ the sets $\{a\,w:w\in\mathcal P_r(F(x,a))\}$,
      $a\in\mathcal A$, are disjoint, $P^{q^0}_{r+1}(x;a\,w)=q^0(a\mid x)P^{q^0}_r(F(x,a);w)$,
      and the claim follows from the recursion of $h$ and the induction hypothesis. -/
      rw [successToGo_succ_of_not_solved S hx, firstHitPaths_succ_of_not_solved S hx,
        Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2), ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun as _ => ?_
        rw [pathProb_succ_cons S _ r hx]
      · intro a _ b _ hab
        refine Finset.disjoint_left.2 fun as ha hb => ?_
        obtain ⟨as₁, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨as₂, -, h⟩ := Finset.mem_image.1 hb
        exact hab (List.cons.inj h).1.symm

@[blueprint "thm:doob-conditional-law"
  (statement := /-- \emph{The Doob-transformed teacher samples from the success-conditioned
    law.} Let $q^0$ be a base teacher, $r$ a horizon and $x$ a state with $h_r(x)>0$. Then
    for every first-hit path $w$ from $x$ with horizon $r$,
    \[
      P^{q^\star}_r(x;w)=\frac{P^{q^0}_r(x;w)}{\sum_{w'\in\mathcal P_r(x)}P^{q^0}_r(x;w')},
    \]
    the base probability of $w$ divided by the total base probability of success, and
    $\sum_{w\in\mathcal P_r(x)}P^{q^\star}_r(x;w)=1$. Hence the stopped rollout of
    $q^\star$ succeeds with probability one and its law is the law of the base rollout
    conditioned on $\{\exists t\le r:\ S_t\in\mathsf G\}$. -/)]
theorem doob_conditional_law (hq : ∀ x, IsPMF (q0 x)) {r : ℕ} {x : X}
    (hpos : 0 < successToGo S q0 r x) :
    (∀ as, IsFirstHit S r x as →
      pathProb S (doobTeacher S q0) r x as
        = pathProb S (fun _ => q0) r x as
          / ∑ bs ∈ firstHitPaths S r x, pathProb S (fun _ => q0) r x bs) ∧
      ∑ as ∈ firstHitPaths S r x, pathProb S (doobTeacher S q0) r x as = 1 := by
  /-- Step 1. The denominator is $h_r(x)$ (normalization). -/
  have hsum := successToGo_eq_sum_firstHitPaths S q0 r x
  refine ⟨fun as h => ?_, ?_⟩
  · /-- Step 2. The formula for a single path is the telescoping identity. -/
    rw [← hsum]
    exact doob_pathProb_eq S hq h hpos
  · /-- Step 3. Summing the telescoping identity over the first-hit paths gives
    $h_r(x)/h_r(x)=1$. -/
    calc ∑ as ∈ firstHitPaths S r x, pathProb S (doobTeacher S q0) r x as
        = ∑ as ∈ firstHitPaths S r x,
            pathProb S (fun _ => q0) r x as / successToGo S q0 r x :=
          Finset.sum_congr rfl fun as has =>
            doob_pathProb_eq S hq ((mem_firstHitPaths S r x as).1 has) hpos
      _ = 1 := by rw [← Finset.sum_div, ← hsum, div_self hpos.ne']

end Total

/-! ### The base rollout that is not stopped -/

section Rollout

variable (S : VerifierSystem X A)

@[blueprint "lem:hits-within-nil"
  (statement := /-- The trajectory of the empty sequence from $x$ visits the solved set if
    and only if $x\in\mathsf G$. -/)]
theorem hitsWithin_nil (x : X) : HitsWithin S x [] ↔ x ∈ S.solved := by
  constructor
  · rintro ⟨i, -, hi⟩
    simpa [VerifierSystem.run] using hi
  · intro hx
    exact ⟨0, Nat.zero_le _, hx⟩

@[blueprint "lem:hits-within-cons"
  (statement := /-- The trajectory of $a\,w$ from $x$ visits the solved set if and only if
    $x\in\mathsf G$ or the trajectory of $w$ from $F(x,a)$ does. -/)]
theorem hitsWithin_cons (x : X) (a : A) (as : List A) :
    HitsWithin S x (a :: as) ↔ x ∈ S.solved ∨ HitsWithin S (S.step x a) as := by
  constructor
  · rintro ⟨i, hi, h⟩
    cases i with
    | zero => exact Or.inl h
    | succ i => exact Or.inr ⟨i, by simpa using hi, h⟩
  · rintro (hx | ⟨i, hi, h⟩)
    · exact ⟨0, Nat.zero_le _, hx⟩
    · exact ⟨i + 1, by simpa using hi, h⟩

@[blueprint "lem:rollout-prob-nil"
  (statement := /-- $R(x;\varepsilon)=1$. -/)]
theorem rolloutProb_nil (q0 : X → A → ℝ) (x : X) : rolloutProb S q0 x [] = 1 := by
  rw [rolloutProb]

@[blueprint "lem:rollout-prob-cons"
  (statement := /-- $R(x;a\,w)=q^0(a\mid x)\,R(F(x,a);w)$. -/)]
theorem rolloutProb_cons (q0 : X → A → ℝ) (x : X) (a : A) (as : List A) :
    rolloutProb S q0 x (a :: as) = q0 x a * rolloutProb S q0 (S.step x a) as := by
  rw [rolloutProb]

variable [Fintype A]

omit S in
@[blueprint "lem:sum-fin-succ-tuple"
  (statement := /-- A sum over tuples of length $r+1$ splits into a sum over the first entry
    and a sum over tuples of length $r$:
    $\sum_{w\in\mathcal A^{r+1}}f(w)=\sum_{a\in\mathcal A}\sum_{w\in\mathcal A^{r}}f(a\,w)$. -/)]
theorem sum_fin_succ_tuple {r : ℕ} (f : (Fin (r + 1) → A) → ℝ) :
    ∑ w, f w = ∑ a, ∑ w : Fin r → A, f (Fin.cons a w) :=
  calc ∑ w, f w = ∑ p : A × (Fin r → A), f (Fin.cons p.1 p.2) :=
        (Fintype.sum_equiv (Fin.consEquiv (fun _ => A) : A × (Fin r → A) ≃ (Fin (r + 1) → A))
          (fun p => f (Fin.cons p.1 p.2)) f fun _ => rfl).symm
    _ = ∑ a, ∑ w : Fin r → A, f (Fin.cons a w) := Fintype.sum_prod_type _

variable {q0 : X → A → ℝ}

@[blueprint "lem:rollout-prob-sum"
  (statement := /-- The probabilities of the action sequences of a fixed length $r$ under the
    base rollout sum to one: $\sum_{w\in\mathcal A^r}R(x;w)=1$. -/)]
theorem sum_rolloutProb (hq : ∀ x, IsPMF (q0 x)) (r : ℕ) (x : X) :
    ∑ w : Fin r → A, rolloutProb S q0 x (List.ofFn w) = 1 := by
  induction r generalizing x with
  | zero => simp [rolloutProb_nil]
  | succ r ih =>
    rw [sum_fin_succ_tuple]
    calc ∑ a, ∑ w : Fin r → A, rolloutProb S q0 x (List.ofFn (Fin.cons a w : Fin (r + 1) → A))
        = ∑ a, q0 x a * ∑ w : Fin r → A, rolloutProb S q0 (S.step x a) (List.ofFn w) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [List.ofFn_cons, rolloutProb_cons]
      _ = 1 := by
          simp only [ih, mul_one]
          exact (hq x).sum_eq_one

open Classical in
@[blueprint "lem:doob-h-eq-hit-prob"
  (statement := /-- \emph{The success-to-go is a hitting probability.} For a base teacher
    $q^0$, the success-to-go is the probability that the base rollout of length $r$ (not
    stopped at solved states) visits the solved set:
    \[
      h_r(x)=\sum_{w\in\mathcal A^r}R(x;w)\,
        \mathbf 1\bigl[\exists i\le r:\ F^*(x,w_1\cdots w_i)\in\mathsf G\bigr]
      =\mathbb P_x^{q^0}(\exists t\le r:\ S_t\in\mathsf G).
    \] -/)]
theorem successToGo_eq_sum_rolloutProb (hq : ∀ x, IsPMF (q0 x)) (r : ℕ) (x : X) :
    successToGo S q0 r x
      = ∑ w : Fin r → A,
          if HitsWithin S x (List.ofFn w) then rolloutProb S q0 x (List.ofFn w) else 0 := by
  induction r generalizing x with
  | zero =>
    by_cases hx : x ∈ S.solved
    · simp [successToGo_of_solved S hx, hitsWithin_nil, hx, rolloutProb_nil]
    · simp [successToGo_zero_of_not_solved S hx, hitsWithin_nil, hx]
  | succ r ih =>
    rw [sum_fin_succ_tuple]
    simp only [List.ofFn_cons, hitsWithin_cons, rolloutProb_cons]
    by_cases hx : x ∈ S.solved
    · /-- If $x\in\mathsf G$ every sequence counts, and the probabilities of all sequences
      of length $r+1$ sum to $1=h_{r+1}(x)$. -/
      rw [successToGo_of_solved S hx]
      simp only [hx, true_or, ↓reduceIte]
      simp only [← Finset.mul_sum, sum_rolloutProb S hq, mul_one]
      exact (hq x).sum_eq_one.symm
    · /-- If $x\notin\mathsf G$, the sequence $a\,w$ visits $\mathsf G$ from $x$ exactly when
      $w$ does from $F(x,a)$; split the sum over the first action and use the recursion of
      $h$ and the induction hypothesis. -/
      rw [successToGo_succ_of_not_solved S hx]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hH : HitsWithin S (S.step x a) (List.ofFn w) <;> simp [hx, hH]

end Rollout

/-! ### Dependence on the remaining horizon -/

@[blueprint "lem:doob-time-dependence-example"
  (statement := /-- \emph{The success-conditioned kernel is not time-homogeneous in general.}
    There are a verifier system with three states and two actions, a base teacher $q^0$, an
    unsolved state $x$ with $h_1(x)>0$ and an action $a$ such that
    $q^\star_1(a\mid x)\ne q^\star_2(a\mid x)$. (States $0,1,2$ with $\mathsf G=\{2\}$;
    from $0$ one action leads to $2$ and the other to $1$; from $1$ every action leads to
    $2$; $q^0$ is uniform. Then $q^\star_1(\cdot\mid 0)$ is a point mass, while
    $q^\star_2(\cdot\mid 0)$ is uniform.) -/)]
theorem exists_doobTeacher_time_dependent :
    ∃ (S : VerifierSystem (Fin 3) Bool) (q0 : Fin 3 → Bool → ℝ) (x : Fin 3) (a : Bool),
      (∀ y, IsPMF (q0 y)) ∧ x ∉ S.solved ∧ 0 < successToGo S q0 1 x ∧
        doobTeacher S q0 1 x a ≠ doobTeacher S q0 2 x a := by
  /-- Step 1. Compute $h_0(2)=h_1(2)=1$, $h_0(1)=0$, $h_1(1)=1$, $h_1(0)=1/2$ and
  $h_2(0)=1$ from the recursion; hence $q^\star_1(a\mid 0)=1$ and
  $q^\star_2(a\mid 0)=1/2$ for the action $a$ leading from $0$ to $2$. -/
  have key : ∀ (S : VerifierSystem (Fin 3) Bool) (q0 : Fin 3 → Bool → ℝ),
      S.solved = {2} → (∀ x a, S.step x a = if x = 0 ∧ a = false then 1 else 2) →
      (∀ x a, q0 x a = 1 / 2) →
      (0 : Fin 3) ∉ S.solved ∧ successToGo S q0 1 0 = 1 / 2 ∧
        doobTeacher S q0 1 0 true = 1 ∧ doobTeacher S q0 2 0 true = 1 / 2 := by
    intro S q0 hsol hstep hq0
    have hs0 : (0 : Fin 3) ∉ S.solved := by
      rw [hsol, Set.mem_singleton_iff]
      decide
    have hs1 : (1 : Fin 3) ∉ S.solved := by
      rw [hsol, Set.mem_singleton_iff]
      decide
    have hs2 : (2 : Fin 3) ∈ S.solved := by
      rw [hsol]
      exact Set.mem_singleton _
    have e0t : S.step 0 true = 2 := by
      rw [hstep]
      decide
    have e0f : S.step 0 false = 1 := by
      rw [hstep]
      decide
    have e1 : ∀ a, S.step 1 a = 2 := by
      intro a
      rw [hstep]
      cases a <;> decide
    have h10 : successToGo S q0 1 0 = 1 / 2 := by
      rw [successToGo_succ_of_not_solved S hs0, Fintype.sum_bool, e0t, e0f,
        successToGo_of_solved S hs2, successToGo_zero_of_not_solved S hs1, hq0, hq0]
      norm_num
    have h11 : successToGo S q0 1 1 = 1 := by
      rw [successToGo_succ_of_not_solved S hs1, Fintype.sum_bool, e1, e1,
        successToGo_of_solved S hs2, hq0, hq0]
      norm_num
    have h20 : successToGo S q0 2 0 = 1 := by
      rw [successToGo_succ_of_not_solved S hs0, Fintype.sum_bool, e0t, e0f,
        successToGo_of_solved S hs2, h11, hq0, hq0]
      norm_num
    refine ⟨hs0, h10, ?_, ?_⟩
    · rw [doobTeacher, e0t, successToGo_of_solved S hs2, h10, hq0]
      norm_num
    · rw [doobTeacher, e0t, successToGo_of_solved S hs2, h20, hq0]
      norm_num
  /-- Step 2. Instantiate the system and conclude $1\ne 1/2$. -/
  obtain ⟨hs0, h10, hd1, hd2⟩ := key ⟨fun x a => if x = 0 ∧ a = false then 1 else 2, {2}⟩
    (fun _ _ => 1 / 2) rfl (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨⟨fun x a => if x = 0 ∧ a = false then 1 else 2, {2}⟩, fun _ _ => 1 / 2, 0, true,
    fun _ => ⟨fun _ => ?_, ?_⟩, hs0, ?_, ?_⟩
  · norm_num
  · rw [Fintype.sum_bool]
    norm_num
  · rw [h10]
    norm_num
  · rw [hd1, hd2]
    norm_num

end LeanStatProve.Hier
