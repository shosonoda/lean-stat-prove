import LeanStatProve.Setting.VerifierSystem

/-!
# Bellman structure of the deterministic reachability MDP

Basic properties of budgeted provability `Reach`, of trajectories and hitting times, the
deterministic Bellman recursion (`prop:app-bellman`), policy evaluation for deterministic
policies, and the identity `V_t^* = sup_π V_t^π`.
-/

open Set

namespace LeanStatProve.VerifierSystem

variable {X A : Type*} (S : VerifierSystem X A)

/-! ### Equation lemmas -/

@[blueprint "lem:reach-zero"
  (statement := /-- $\mathrm{Prov}_0(x)\iff x\in\mathsf G$. -/)]
theorem reach_zero (x : X) : S.Reach 0 x ↔ x ∈ S.solved := Iff.rfl

@[blueprint "lem:reach-succ"
  (statement := /-- $\mathrm{Prov}_{t+1}(x)\iff x\in\mathsf G\ \lor\
    \exists a,\ \mathrm{Prov}_t(F(x,a))$. -/)]
theorem reach_succ (t : ℕ) (x : X) :
    S.Reach (t + 1) x ↔ x ∈ S.solved ∨ ∃ a, S.Reach t (S.step x a) := Iff.rfl

@[blueprint "lem:traj-zero"
  (statement := /-- $X_0=x$. -/)]
theorem traj_zero (π : ℕ → X → A) (B : ℕ) (x : X) : S.traj π B 0 x = x := rfl

@[blueprint "lem:traj-succ"
  (statement := /-- $X_{s+1}=F(X_s,\pi_{B-s}(X_s))$. -/)]
theorem traj_succ (π : ℕ → X → A) (B s : ℕ) (x : X) :
    S.traj π B (s + 1) x = S.step (S.traj π B s x) (π (B - s) (S.traj π B s x)) := rfl

@[blueprint "lem:run-nil"
  (statement := /-- Executing the empty sequence of actions does not move the state. -/)]
theorem run_nil (x : X) : S.run x [] = x := rfl

@[blueprint "lem:run-cons"
  (statement := /-- Executing $a_1,a_2,\dots,a_k$ from $x$ is executing $a_2,\dots,a_k$ from
    $F(x,a_1)$. -/)]
theorem run_cons (x : X) (a : A) (as : List A) :
    S.run x (a :: as) = S.run (S.step x a) as := rfl

@[blueprint "lem:qstar-succ"
  (statement := /-- $Q_{t+1}^*(x,a)=V_t^*(F(x,a))$. -/)]
theorem qstar_succ (t : ℕ) (x : X) (a : A) :
    S.Qstar (t + 1) (x, a) = S.Vstar t (S.step x a) := rfl

/-! ### Budgeted provability -/

@[blueprint "lem:reach-succ-of-reach"
  (statement := /-- $\mathrm{Prov}_t(x)\Rightarrow\mathrm{Prov}_{t+1}(x)$. -/)]
theorem reach_succ_of_reach {t : ℕ} {x : X} (hx : S.Reach t x) : S.Reach (t + 1) x := by
  induction t generalizing x with
  | zero => exact (S.reach_succ 0 x).2 (Or.inl ((S.reach_zero x).1 hx))
  | succ t ih =>
    rcases (S.reach_succ t x).1 hx with hx | ⟨a, ha⟩
    · exact (S.reach_succ (t + 1) x).2 (Or.inl hx)
    · exact (S.reach_succ (t + 1) x).2 (Or.inr ⟨a, ih ha⟩)

@[blueprint "lem:reach-mono"
  (statement := /-- Budgeted provability is monotone in the budget: if $t\le t'$ then
    $\mathrm{Prov}_t(x)\Rightarrow\mathrm{Prov}_{t'}(x)$. -/)]
theorem reach_mono {t t' : ℕ} (h : t ≤ t') {x : X} (hx : S.Reach t x) : S.Reach t' x := by
  /-- Induction on $t'\ge t$, using
  $\mathrm{Prov}_{t'}(x)\Rightarrow\mathrm{Prov}_{t'+1}(x)$ (itself an induction on the
  budget). -/
  induction h with
  | refl => exact hx
  | step _ ih => exact S.reach_succ_of_reach ih

@[blueprint "lem:reach-of-solved"
  (statement := /-- A solved state is provable with any budget:
    $x\in\mathsf G\Rightarrow\mathrm{Prov}_t(x)$. -/)]
theorem reach_of_solved {x : X} (hx : x ∈ S.solved) (t : ℕ) : S.Reach t x :=
  S.reach_mono (Nat.zero_le t) ((S.reach_zero x).2 hx)

@[blueprint "lem:reach-run"
  (statement := /-- $\mathrm{Prov}_t(x)$ holds if and only if some sequence of at most $t$
    actions leads from $x$ to a solved state. -/)]
theorem reach_iff_exists_run (t : ℕ) (x : X) :
    S.Reach t x ↔ ∃ as : List A, as.length ≤ t ∧ S.run x as ∈ S.solved := by
  /-- Induction on $t$. For $t=0$ the only admissible sequence is the empty one. For $t+1$,
  either $x\in\mathsf G$ (empty sequence), or the first action $a$ is split off and the
  induction hypothesis is applied to $F(x,a)$. -/
  induction t generalizing x with
  | zero =>
    constructor
    · intro hx
      exact ⟨[], le_rfl, (S.reach_zero x).1 hx⟩
    · rintro ⟨as, hl, h⟩
      cases as with
      | nil => exact (S.reach_zero x).2 h
      | cons a as => exact absurd hl (by simp)
  | succ t ih =>
    constructor
    · intro hx
      rcases (S.reach_succ t x).1 hx with hx | ⟨a, ha⟩
      · exact ⟨[], Nat.zero_le _, hx⟩
      · obtain ⟨as, hl, h⟩ := (ih (S.step x a)).1 ha
        exact ⟨a :: as, Nat.succ_le_succ hl, h⟩
    · rintro ⟨as, hl, h⟩
      cases as with
      | nil => exact (S.reach_succ t x).2 (Or.inl h)
      | cons a as =>
        exact (S.reach_succ t x).2
          (Or.inr ⟨a, (ih (S.step x a)).2 ⟨as, Nat.le_of_succ_le_succ hl, h⟩⟩)

/-! ### The optimal value -/

@[blueprint "lem:vstar-of-reach"
  (statement := /-- If $\mathrm{Prov}_t(x)$ then $V_t^*(x)=1$. -/)]
theorem vstar_of_reach {t : ℕ} {x : X} (h : S.Reach t x) : S.Vstar t x = 1 := by
  unfold Vstar
  exact Set.indicator_of_mem (s := {x | S.Reach t x}) h _

@[blueprint "lem:vstar-of-not-reach"
  (statement := /-- If $\mathrm{Prov}_t(x)$ fails then $V_t^*(x)=0$. -/)]
theorem vstar_of_not_reach {t : ℕ} {x : X} (h : ¬ S.Reach t x) : S.Vstar t x = 0 := by
  unfold Vstar
  exact Set.indicator_of_notMem (s := {x | S.Reach t x}) h _

@[blueprint "lem:vstar-eq-one-iff"
  (statement := /-- $V_t^*(x)=1\iff\mathrm{Prov}_t(x)$. -/)]
theorem vstar_eq_one_iff {t : ℕ} {x : X} : S.Vstar t x = 1 ↔ S.Reach t x := by
  refine ⟨fun h => ?_, S.vstar_of_reach⟩
  by_contra hn
  rw [S.vstar_of_not_reach hn] at h
  exact zero_ne_one h

@[blueprint "lem:vstar-eq-zero-iff"
  (statement := /-- $V_t^*(x)=0\iff\neg\mathrm{Prov}_t(x)$. -/)]
theorem vstar_eq_zero_iff {t : ℕ} {x : X} : S.Vstar t x = 0 ↔ ¬ S.Reach t x := by
  refine ⟨fun h hr => ?_, S.vstar_of_not_reach⟩
  rw [S.vstar_of_reach hr] at h
  exact one_ne_zero h

@[blueprint "lem:vstar-range"
  (statement := /-- $V_t^*(x)\in\{0,1\}$; in particular $0\le V_t^*(x)\le 1$. -/)]
theorem vstar_eq_zero_or_one (t : ℕ) (x : X) : S.Vstar t x = 0 ∨ S.Vstar t x = 1 := by
  /-- $V_t^*$ is the indicator of $\{\mathrm{Prov}_t\}$. -/
  by_cases h : S.Reach t x
  · exact Or.inr (S.vstar_of_reach h)
  · exact Or.inl (S.vstar_of_not_reach h)

@[blueprint "lem:vstar-nonneg"
  (statement := /-- $0\le V_t^*(x)$. -/)]
theorem vstar_nonneg (t : ℕ) (x : X) : 0 ≤ S.Vstar t x := by
  rcases S.vstar_eq_zero_or_one t x with h | h <;> rw [h]
  exact zero_le_one

@[blueprint "lem:vstar-le-one"
  (statement := /-- $V_t^*(x)\le 1$. -/)]
theorem vstar_le_one (t : ℕ) (x : X) : S.Vstar t x ≤ 1 := by
  rcases S.vstar_eq_zero_or_one t x with h | h <;> rw [h]
  exact zero_le_one

@[blueprint "lem:vstar-mono"
  (statement := /-- $V_t^*(x)\le V_{t'}^*(x)$ for $t\le t'$. -/)]
theorem vstar_mono {t t' : ℕ} (h : t ≤ t') (x : X) : S.Vstar t x ≤ S.Vstar t' x := by
  by_cases hr : S.Reach t x
  · rw [S.vstar_of_reach hr, S.vstar_of_reach (S.reach_mono h hr)]
  · rw [S.vstar_of_not_reach hr]
    exact S.vstar_nonneg t' x

@[blueprint "lem:qstar-range"
  (statement := /-- $Q_t^*(x,a)\in\{0,1\}$. -/)]
theorem qstar_eq_zero_or_one (t : ℕ) (z : X × A) : S.Qstar t z = 0 ∨ S.Qstar t z = 1 :=
  S.vstar_eq_zero_or_one (t - 1) (S.step z.1 z.2)

@[blueprint "lem:qstar-nonneg"
  (statement := /-- $0\le Q_t^*(x,a)$. -/)]
theorem qstar_nonneg (t : ℕ) (z : X × A) : 0 ≤ S.Qstar t z :=
  S.vstar_nonneg (t - 1) (S.step z.1 z.2)

@[blueprint "lem:qstar-le-one"
  (statement := /-- $Q_t^*(x,a)\le 1$. -/)]
theorem qstar_le_one (t : ℕ) (z : X × A) : S.Qstar t z ≤ 1 :=
  S.vstar_le_one (t - 1) (S.step z.1 z.2)

@[blueprint "lem:qstar-bddabove"
  (statement := /-- The family $(Q_t^*(x,a))_{a\in\mathcal A}$ is bounded above (by $1$). -/)]
theorem bddAbove_range_qstar (t : ℕ) (x : X) :
    BddAbove (Set.range fun a => S.Qstar t (x, a)) :=
  ⟨1, by rintro _ ⟨a, rfl⟩; exact S.qstar_le_one t (x, a)⟩

@[blueprint "lem:qstar-sup-nonneg"
  (statement := /-- $0\le\sup_{a}Q_t^*(x,a)$ (the supremum of the empty family being $0$). -/)]
theorem iSup_qstar_nonneg (t : ℕ) (x : X) : 0 ≤ ⨆ a, S.Qstar t (x, a) :=
  Real.iSup_nonneg fun a => S.qstar_nonneg t (x, a)

@[blueprint "lem:qstar-sup-le-one"
  (statement := /-- $\sup_{a}Q_t^*(x,a)\le 1$. -/)]
theorem iSup_qstar_le_one (t : ℕ) (x : X) : ⨆ a, S.Qstar t (x, a) ≤ 1 :=
  Real.iSup_le (fun a => S.qstar_le_one t (x, a)) zero_le_one

@[blueprint "lem:qstar-sup-eq-one-iff"
  (statement := /-- $\sup_{a}Q_{t+1}^*(x,a)=1$ if and only if
    $\mathrm{Prov}_t(F(x,a))$ for some action $a$; otherwise the supremum is $0$. -/)]
theorem iSup_qstar_succ_eq_one_iff (t : ℕ) (x : X) :
    ⨆ a, S.Qstar (t + 1) (x, a) = 1 ↔ ∃ a, S.Reach t (S.step x a) := by
  constructor
  · intro h
    by_contra hne
    have h0 : ∀ a, S.Qstar (t + 1) (x, a) ≤ 0 := fun a => by
      rw [S.qstar_succ, S.vstar_of_not_reach fun hr => hne ⟨a, hr⟩]
    have h1 : ⨆ a, S.Qstar (t + 1) (x, a) ≤ 0 := Real.iSup_le h0 le_rfl
    rw [h] at h1
    exact absurd h1 (not_le.2 zero_lt_one)
  · rintro ⟨a, ha⟩
    refine le_antisymm (S.iSup_qstar_le_one (t + 1) x) ?_
    refine le_ciSup_of_le (S.bddAbove_range_qstar (t + 1) x) a ?_
    rw [S.qstar_succ, S.vstar_of_reach ha]

@[blueprint "lem:qstar-sup-eq-zero"
  (statement := /-- If $\mathrm{Prov}_t(F(x,a))$ fails for every action $a$, then
    $\sup_{a}Q_{t+1}^*(x,a)=0$. -/)]
theorem iSup_qstar_succ_eq_zero {t : ℕ} {x : X} (h : ¬ ∃ a, S.Reach t (S.step x a)) :
    ⨆ a, S.Qstar (t + 1) (x, a) = 0 := by
  refine le_antisymm (Real.iSup_le (fun a => ?_) le_rfl) (S.iSup_qstar_nonneg (t + 1) x)
  rw [S.qstar_succ, S.vstar_of_not_reach fun hr => h ⟨a, hr⟩]

@[blueprint "prop:app-bellman"
  (statement := /-- \emph{Deterministic Bellman recursion.}
    $V_0^*(x)=\mathbf 1[x\in\mathsf G]$ and, for every remaining horizon $t\ge 1$,
    \[
      V_t^*(x)=\mathbf 1[x\in\mathsf G]\ \vee\ \sup_{a\in\mathcal A}Q_t^*(x,a).
    \] -/)]
theorem bellman :
    (∀ x, S.Vstar 0 x = S.solved.indicator (fun _ => (1 : ℝ)) x) ∧
    ∀ t, 1 ≤ t → ∀ x,
      S.Vstar t x = max (S.solved.indicator (fun _ => (1 : ℝ)) x) (⨆ a, S.Qstar t (x, a)) := by
  refine ⟨fun x => ?_, fun t ht x => ?_⟩
  · /-- \emph{Horizon $0$.} $V_0^*=\mathbf 1[\mathrm{Prov}_0]$ and
    $\mathrm{Prov}_0(x)\iff x\in\mathsf G$. -/
    by_cases hx : x ∈ S.solved
    · rw [S.vstar_of_reach ((S.reach_zero x).2 hx), Set.indicator_of_mem hx]
    · rw [S.vstar_of_not_reach fun h => hx ((S.reach_zero x).1 h), Set.indicator_of_notMem hx]
  · /-- \emph{Horizon $t\ge 1$.} Write $t=t'+1$, so that $Q_t^*(x,a)=V_{t'}^*(F(x,a))$ is
    $\{0,1\}$-valued and $0\le\sup_a Q_t^*(x,a)\le 1$ (also when $\mathcal A$ is empty,
    the supremum being $0$ then). -/
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
    by_cases hx : x ∈ S.solved
    · /-- If $x\in\mathsf G$, both sides are $1$. -/
      rw [S.vstar_of_reach (S.reach_of_solved hx _), Set.indicator_of_mem hx,
        max_eq_left (S.iSup_qstar_le_one (t + 1) x)]
    · /-- If $x\notin\mathsf G$, the right-hand side is $\sup_a Q_t^*(x,a)$, and
      $\mathrm{Prov}_{t'+1}(x)\iff\exists a,\ \mathrm{Prov}_{t'}(F(x,a))$: if such an
      action exists, both sides are $1$; otherwise every $Q_t^*(x,a)$ vanishes and both
      sides are $0$. -/
      rw [Set.indicator_of_notMem hx, max_eq_right (S.iSup_qstar_nonneg (t + 1) x)]
      by_cases h : ∃ a, S.Reach t (S.step x a)
      · rw [S.vstar_of_reach ((S.reach_succ t x).2 (Or.inr h)),
          (S.iSup_qstar_succ_eq_one_iff t x).2 h]
      · rw [S.iSup_qstar_succ_eq_zero h]
        refine S.vstar_of_not_reach fun hr => ?_
        rcases (S.reach_succ t x).1 hr with h' | h'
        · exact hx h'
        · exact h h'

/-! ### Trajectories, hitting times and policy values -/

@[blueprint "lem:le-hit"
  (statement := /-- $T_{\mathsf G}(x)\ge s$ if and only if $X_k\notin\mathsf G$ for every
    $k<s$. -/)]
theorem le_hit_iff (π : ℕ → X → A) (B s : ℕ) (x : X) :
    (s : ℕ∞) ≤ S.hit π B x ↔ ∀ k < s, S.traj π B k x ∉ S.solved := by
  /-- $T_{\mathsf G}(x)$ is the infimum of the $k$ with $X_k\in\mathsf G$, so
  $s\le T_{\mathsf G}(x)$ iff $s\le k$ for all such $k$, which is the contrapositive of the
  claim. -/
  simp only [hit, le_iInf_iff]
  constructor
  · intro h k hk hmem
    exact absurd (Nat.cast_le.1 (h k hmem)) (not_le.2 hk)
  · intro h k hmem
    exact Nat.cast_le.2 (not_lt.1 fun hk => h k hk hmem)

@[blueprint "lem:hit-le"
  (statement := /-- $T_{\mathsf G}(x)\le n$ if and only if $X_s\in\mathsf G$ for some
    $s\le n$. -/)]
theorem hit_le_iff (π : ℕ → X → A) (B n : ℕ) (x : X) :
    S.hit π B x ≤ (n : ℕ∞) ↔ ∃ s ≤ n, S.traj π B s x ∈ S.solved := by
  constructor
  · intro h
    by_contra hne
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ S.hit π B x :=
      (S.le_hit_iff π B (n + 1) x).2 fun k hk hmem => hne ⟨k, Nat.lt_succ_iff.1 hk, hmem⟩
    have h2 : n + 1 ≤ n := Nat.cast_le.1 (h1.trans h)
    omega
  · rintro ⟨s, hs, hmem⟩
    have h1 : S.hit π B x ≤ (s : ℕ∞) := by
      unfold hit
      exact iInf₂_le s hmem
    exact h1.trans (Nat.cast_le.2 hs)

-- The hypothesis `hs : s ≤ B` of the paper's statement is not needed (truncated subtraction).
set_option linter.unusedVariables false in
@[blueprint "lem:traj-shift"
  (statement := /-- The trajectory with budget $B$ observed from elapsed step $s\le B$ on is
    the trajectory with budget $B-s$ started at $X_s$. -/)]
theorem traj_add (π : ℕ → X → A) (B s k : ℕ) (hs : s ≤ B) (x : X) :
    S.traj π B (s + k) x = S.traj π (B - s) k (S.traj π B s x) := by
  /-- Induction on $k$: at elapsed step $s+k$ the first run plays
  $\pi_{B-(s+k)}$ and the second one plays $\pi_{(B-s)-k}$, which is the same. -/
  induction k with
  | zero => rfl
  | succ k ih =>
    change S.step (S.traj π B (s + k) x) (π (B - (s + k)) (S.traj π B (s + k) x)) =
      S.step (S.traj π (B - s) k (S.traj π B s x))
        (π (B - s - k) (S.traj π (B - s) k (S.traj π B s x)))
    rw [ih, Nat.sub_add_eq]

@[blueprint "lem:traj-succ-budget"
  (statement := /-- The trajectory with budget $t+1$ after its first step is the trajectory
    with budget $t$ started at $F(x,\pi_{t+1}(x))$:
    $X_{k+1}^{(t+1)}(x)=X_k^{(t)}(F(x,\pi_{t+1}(x)))$. -/)]
theorem traj_succ_budget (π : ℕ → X → A) (t k : ℕ) (x : X) :
    S.traj π (t + 1) (k + 1) x = S.traj π t k (S.step x (π (t + 1) x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change S.step (S.traj π (t + 1) (k + 1) x)
        (π (t + 1 - (k + 1)) (S.traj π (t + 1) (k + 1) x)) =
      S.step (S.traj π t k (S.step x (π (t + 1) x)))
        (π (t - k) (S.traj π t k (S.step x (π (t + 1) x))))
    rw [ih, Nat.add_sub_add_right]

@[blueprint "lem:vpi-of-hit-le"
  (statement := /-- If $T_{\mathsf G}(x)\le B$ then $V_B^\pi(x)=1$. -/)]
theorem vpi_of_hit_le {π : ℕ → X → A} {B : ℕ} {x : X} (h : S.hit π B x ≤ (B : ℕ∞)) :
    S.Vpi π B x = 1 := by
  unfold Vpi
  exact Set.indicator_of_mem (s := {x | S.hit π B x ≤ (B : ℕ∞)}) h _

@[blueprint "lem:vpi-of-not-hit-le"
  (statement := /-- If $T_{\mathsf G}(x)>B$ then $V_B^\pi(x)=0$. -/)]
theorem vpi_of_not_hit_le {π : ℕ → X → A} {B : ℕ} {x : X} (h : ¬ S.hit π B x ≤ (B : ℕ∞)) :
    S.Vpi π B x = 0 := by
  unfold Vpi
  exact Set.indicator_of_notMem (s := {x | S.hit π B x ≤ (B : ℕ∞)}) h _

@[blueprint "lem:vpi-eq-one-iff"
  (statement := /-- $V_B^\pi(x)=1\iff T_{\mathsf G}(x)\le B$. -/)]
theorem vpi_eq_one_iff {π : ℕ → X → A} {B : ℕ} {x : X} :
    S.Vpi π B x = 1 ↔ S.hit π B x ≤ (B : ℕ∞) := by
  refine ⟨fun h => ?_, S.vpi_of_hit_le⟩
  by_contra hn
  rw [S.vpi_of_not_hit_le hn] at h
  exact zero_ne_one h

@[blueprint "lem:vpi-eq-zero-iff"
  (statement := /-- $V_B^\pi(x)=0\iff T_{\mathsf G}(x)>B$. -/)]
theorem vpi_eq_zero_iff {π : ℕ → X → A} {B : ℕ} {x : X} :
    S.Vpi π B x = 0 ↔ ¬ S.hit π B x ≤ (B : ℕ∞) := by
  refine ⟨fun h hr => ?_, S.vpi_of_not_hit_le⟩
  rw [S.vpi_of_hit_le hr] at h
  exact one_ne_zero h

@[blueprint "lem:vpi-eq-one-iff-exists"
  (statement := /-- $V_B^\pi(x)=1$ if and only if $X_s\in\mathsf G$ for some $s\le B$. -/)]
theorem vpi_eq_one_iff_exists {π : ℕ → X → A} {B : ℕ} {x : X} :
    S.Vpi π B x = 1 ↔ ∃ s ≤ B, S.traj π B s x ∈ S.solved :=
  S.vpi_eq_one_iff.trans (S.hit_le_iff π B B x)

@[blueprint "lem:vpi-eq-zero-iff-forall"
  (statement := /-- $V_B^\pi(x)=0$ if and only if $X_s\notin\mathsf G$ for every
    $s\le B$. -/)]
theorem vpi_eq_zero_iff_forall {π : ℕ → X → A} {B : ℕ} {x : X} :
    S.Vpi π B x = 0 ↔ ∀ s ≤ B, S.traj π B s x ∉ S.solved := by
  rw [S.vpi_eq_zero_iff, S.hit_le_iff]
  constructor
  · intro h s hs hmem
    exact h ⟨s, hs, hmem⟩
  · rintro h ⟨s, hs, hmem⟩
    exact h s hs hmem

@[blueprint "lem:vpi-range"
  (statement := /-- $V_B^\pi(x)\in\{0,1\}$. -/)]
theorem vpi_eq_zero_or_one (π : ℕ → X → A) (B : ℕ) (x : X) :
    S.Vpi π B x = 0 ∨ S.Vpi π B x = 1 := by
  by_cases h : S.hit π B x ≤ (B : ℕ∞)
  · exact Or.inr (S.vpi_of_hit_le h)
  · exact Or.inl (S.vpi_of_not_hit_le h)

@[blueprint "lem:vpi-nonneg"
  (statement := /-- $0\le V_B^\pi(x)$. -/)]
theorem vpi_nonneg (π : ℕ → X → A) (B : ℕ) (x : X) : 0 ≤ S.Vpi π B x := by
  rcases S.vpi_eq_zero_or_one π B x with h | h <;> rw [h]
  exact zero_le_one

@[blueprint "lem:vpi-le-one"
  (statement := /-- $V_B^\pi(x)\le 1$. -/)]
theorem vpi_le_one (π : ℕ → X → A) (B : ℕ) (x : X) : S.Vpi π B x ≤ 1 := by
  rcases S.vpi_eq_zero_or_one π B x with h | h <;> rw [h]
  exact zero_le_one

@[blueprint "lem:vpi-rec"
  (statement := /-- \emph{Policy evaluation.} $V_0^\pi(x)=\mathbf 1[x\in\mathsf G]$ and
    $V_{t+1}^\pi(x)=\mathbf 1[x\in\mathsf G]\vee V_t^\pi(F(x,\pi_{t+1}(x)))$. -/)]
theorem vpi_rec (π : ℕ → X → A) :
    (∀ x, S.Vpi π 0 x = S.solved.indicator (fun _ => (1 : ℝ)) x) ∧
    ∀ t x, S.Vpi π (t + 1) x =
      max (S.solved.indicator (fun _ => (1 : ℝ)) x) (S.Vpi π t (S.step x (π (t + 1) x))) := by
  refine ⟨fun x => ?_, fun t x => ?_⟩
  · /-- \emph{Budget $0$.} $V_0^\pi(x)=1$ iff $X_s\in\mathsf G$ for some $s\le 0$, i.e.
    iff $x=X_0\in\mathsf G$. -/
    by_cases hx : x ∈ S.solved
    · rw [Set.indicator_of_mem hx]
      exact S.vpi_eq_one_iff_exists.2 ⟨0, le_rfl, hx⟩
    · rw [Set.indicator_of_notMem hx]
      refine S.vpi_eq_zero_iff_forall.2 fun s hs hmem => ?_
      obtain rfl : s = 0 := Nat.le_zero.1 hs
      exact hx hmem
  · /-- \emph{Budget $t+1$.} If $x\in\mathsf G$ both sides are $1$ ($X_0=x$). -/
    by_cases hx : x ∈ S.solved
    · rw [Set.indicator_of_mem hx, max_eq_left (S.vpi_le_one π t _)]
      exact S.vpi_eq_one_iff_exists.2 ⟨0, Nat.zero_le _, hx⟩
    · /-- If $x\notin\mathsf G$, the right-hand side is $V_t^\pi(y)$ with
      $y=F(x,\pi_{t+1}(x))$. Since $X_{k+1}^{(t+1)}(x)=X_k^{(t)}(y)$, the run from $x$ with
      budget $t+1$ hits $\mathsf G$ at some step $\le t+1$ (necessarily $\ge 1$) iff the
      run from $y$ with budget $t$ hits $\mathsf G$ at some step $\le t$. -/
      rw [Set.indicator_of_notMem hx, max_eq_right (S.vpi_nonneg π t _)]
      by_cases h : ∃ s ≤ t, S.traj π t s (S.step x (π (t + 1) x)) ∈ S.solved
      · obtain ⟨s, hs, hmem⟩ := h
        rw [S.vpi_eq_one_iff_exists.2 ⟨s, hs, hmem⟩]
        refine S.vpi_eq_one_iff_exists.2 ⟨s + 1, Nat.succ_le_succ hs, ?_⟩
        rw [S.traj_succ_budget]
        exact hmem
      · rw [S.vpi_eq_zero_iff_forall.2 fun s hs hmem => h ⟨s, hs, hmem⟩]
        refine S.vpi_eq_zero_iff_forall.2 fun s hs hmem => ?_
        cases s with
        | zero => exact hx hmem
        | succ s =>
          rw [S.traj_succ_budget] at hmem
          exact h ⟨s, Nat.le_of_succ_le_succ hs, hmem⟩

@[blueprint "lem:reach-of-traj"
  (statement := /-- If the run of a policy $\pi$ with budget $t$ is in $\mathsf G$ at some
    step $s\le t$, then $\mathrm{Prov}_t(x)$. -/)]
theorem reach_of_traj_mem_solved (π : ℕ → X → A) {t s : ℕ} (hs : s ≤ t) {x : X}
    (h : S.traj π t s x ∈ S.solved) : S.Reach t x := by
  induction t generalizing s x with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.1 hs
    exact (S.reach_zero x).2 h
  | succ t ih =>
    cases s with
    | zero => exact S.reach_of_solved h _
    | succ s =>
      rw [S.traj_succ_budget] at h
      exact (S.reach_succ t x).2 (Or.inr ⟨_, ih (Nat.le_of_succ_le_succ hs) h⟩)

@[blueprint "lem:vpi-le-vstar"
  (statement := /-- $V_t^\pi(x)\le V_t^*(x)$ for every deterministic policy $\pi$. -/)]
theorem vpi_le_vstar (π : ℕ → X → A) (t : ℕ) (x : X) : S.Vpi π t x ≤ S.Vstar t x := by
  /-- If $V_t^\pi(x)=0$ there is nothing to prove. Otherwise $V_t^\pi(x)=1$, the run of
  $\pi$ is in $\mathsf G$ at some step $s\le t$, the actions played give
  $\mathrm{Prov}_t(x)$ (induction on $t$), and $V_t^*(x)=1$. -/
  rcases S.vpi_eq_zero_or_one π t x with h | h
  · rw [h]
    exact S.vstar_nonneg t x
  · obtain ⟨s, hs, hmem⟩ := S.vpi_eq_one_iff_exists.1 h
    rw [h, S.vstar_of_reach (S.reach_of_traj_mem_solved π hs hmem)]

@[blueprint "lem:optimal-policy"
  (statement := /-- If $\mathcal A$ is nonempty, there is a deterministic Markov policy
    $\pi^*$ that is optimal for every budget and every state:
    $V_t^{\pi^*}(x)=V_t^*(x)$. -/)]
theorem exists_optimal_policy [Nonempty A] :
    ∃ π : ℕ → X → A, ∀ t x, S.Vpi π t x = S.Vstar t x := by
  /-- \emph{Step 1 (greedy policy).} By choice, let $\pi^*_{t+1}(x)$ be an action $a$ with
  $\mathrm{Prov}_t(F(x,a))$ whenever such an action exists, and an arbitrary action
  otherwise. -/
  have hch : ∀ (t : ℕ) (x : X), ∃ a : A,
      (∃ a', S.Reach t (S.step x a')) → S.Reach t (S.step x a) := by
    intro t x
    by_cases h : ∃ a', S.Reach t (S.step x a')
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨Classical.arbitrary A, fun h' => absurd h' h⟩
  choose f hf using hch
  obtain ⟨π, hπ⟩ : ∃ π : ℕ → X → A, ∀ (t : ℕ) (x : X),
      (∃ a, S.Reach t (S.step x a)) → S.Reach t (S.step x (π (t + 1) x)) :=
    ⟨fun t x => f (t - 1) x, fun t x h => hf t x h⟩
  refine ⟨π, ?_⟩
  /-- \emph{Step 2.} If $\mathrm{Prov}_t(x)$ then the run of $\pi^*$ with budget $t$ from
  $x$ is in $\mathsf G$ at some step $s\le t$: induction on $t$, using
  $X_{k+1}^{(t+1)}(x)=X_k^{(t)}(F(x,\pi^*_{t+1}(x)))$ and
  $\mathrm{Prov}_t(F(x,\pi^*_{t+1}(x)))$ when $x\notin\mathsf G$. -/
  have key : ∀ (t : ℕ) (x : X), S.Reach t x → ∃ s ≤ t, S.traj π t s x ∈ S.solved := by
    intro t
    induction t with
    | zero => exact fun x hx => ⟨0, le_rfl, (S.reach_zero x).1 hx⟩
    | succ t ih =>
      intro x hx
      rcases (S.reach_succ t x).1 hx with hx | hex
      · exact ⟨0, Nat.zero_le _, hx⟩
      · obtain ⟨s, hs, hmem⟩ := ih _ (hπ t x hex)
        refine ⟨s + 1, Nat.succ_le_succ hs, ?_⟩
        rw [S.traj_succ_budget]
        exact hmem
  /-- \emph{Step 3.} Hence $V_t^{\pi^*}(x)=1=V_t^*(x)$ when $\mathrm{Prov}_t(x)$, and
  $0\le V_t^{\pi^*}(x)\le V_t^*(x)=0$ otherwise. -/
  intro t x
  by_cases h : S.Reach t x
  · rw [S.vstar_of_reach h]
    exact S.vpi_eq_one_iff_exists.2 (key t x h)
  · have hle := S.vpi_le_vstar π t x
    rw [S.vstar_of_not_reach h] at hle ⊢
    exact le_antisymm hle (S.vpi_nonneg π t x)

@[blueprint "thm:vstar-sup"
  (statement := /-- If $\mathcal A$ is nonempty, $V_t^*(x)=\sup_\pi V_t^\pi(x)$, the supremum
    being over deterministic Markov policies. This is the paper's definition of $V_t^*$. -/)]
theorem vstar_eq_iSup_vpi [Nonempty A] (t : ℕ) (x : X) :
    S.Vstar t x = ⨆ π : ℕ → X → A, S.Vpi π t x := by
  /-- The family $(V_t^\pi(x))_\pi$ is bounded above by $1$. Every member is
  $\le V_t^*(x)$, and the optimal policy $\pi^*$ attains $V_t^*(x)$. -/
  obtain ⟨π, hπ⟩ := S.exists_optimal_policy
  have hbdd : BddAbove (Set.range fun π : ℕ → X → A => S.Vpi π t x) :=
    ⟨1, by rintro _ ⟨π, rfl⟩; exact S.vpi_le_one π t x⟩
  apply le_antisymm
  · rw [← hπ t x]
    exact le_ciSup hbdd π
  · exact ciSup_le fun π => S.vpi_le_vstar π t x

@[blueprint "lem:bellman-maximizer"
  (statement := /-- If $\mathcal A$ is nonempty, the supremum $\sup_{a}Q_t^*(x,a)$ is attained
    at every state (because $Q_t^*$ is $\{0,1\}$-valued; no compactness is needed). -/)]
theorem exists_bellman_maximizer [Nonempty A] (t : ℕ) (x : X) :
    ∃ a, ∀ a', S.Qstar t (x, a') ≤ S.Qstar t (x, a) := by
  /-- If $Q_t^*(x,a)=1$ for some $a$, this $a$ is a maximizer since $Q_t^*\le 1$. Otherwise
  $Q_t^*(x,\cdot)\equiv 0$ and any action is a maximizer. -/
  by_cases h : ∃ a, S.Qstar t (x, a) = 1
  · obtain ⟨a, ha⟩ := h
    exact ⟨a, fun a' => by rw [ha]; exact S.qstar_le_one t (x, a')⟩
  · have h0 : ∀ a, S.Qstar t (x, a) = 0 := fun a =>
      (S.qstar_eq_zero_or_one t (x, a)).resolve_right fun h1 => h ⟨a, h1⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨a, fun a' => by rw [h0 a', h0 a]⟩

end LeanStatProve.VerifierSystem
