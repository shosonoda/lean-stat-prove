import LeanStatProve.Hier.Setting.Certificate
import LeanStatProve.MDP.Bellman

/-!
# Unfolding soundness and the decision counts of the cut family

* `BlockCert.unf_eq`, `BlockCert.flatLen_eq`: the unfolding equation and the length of the
  unfolded word.
* `GoalSystem.flat_run_frame`: the frame property of the flat system (a run that succeeds on
  a stack succeeds on every extension of the stack and leaves the extension untouched).
* `GoalSystem.flat_run_of_local_run`: a successful run of the local verifier is simulated by
  the flat run of the script in which every call is replaced by a flat proof of the called
  interface.
* `unfolding_sound` (`lem:unfolding-soundness`): if every block below `v` is locally valid,
  the unfolded word of `v` is a flat proof of the interface of `v`. The high-level layer adds
  no logical strength.
* `cutCert_locallyValid`, `cutCert_counts`, `cutCert_flat_reach`: the certificate of the cut
  family is valid, has `d + 1` blocks, `ℓ + d` low-level symbols and `2 d` calls, and unfolds
  to a flat proof of length `2^d ℓ + 2^d - 1` (`ex:two-m`).
-/

namespace LeanStatProve.Hier

/-! ### The unfolding and its length -/

namespace BlockCert

variable {A : Type*} {n : ℕ}

@[blueprint "lem:unf-eq"
  (statement := /-- \emph{Unfolding equation.} $\operatorname{Unf}(v)$ is the concatenation,
    over the symbols of the local script $c_v$, of the one-letter word $a$ for a low-level
    action $a$ and of the word $\operatorname{Unf}(w)$ for a call $\operatorname{call}(w)$. -/)]
theorem unf_eq (C : BlockCert A n) (v : Fin n) :
    C.unf v = (C.script v).flatMap
      (Sum.elim (fun a => [a]) fun w => C.unf (Fin.castLE v.is_lt.le w)) := by
  rw [unf]

@[blueprint "lem:n-low-add-n-call"
  (statement := /-- Every symbol of a local script is a low-level action or a call:
    $n_{\mathrm{lo}}(v)+n_{\mathrm{call}}(v)=|c_v|$. -/)]
theorem nLow_add_nCall (C : BlockCert A n) (v : Fin n) :
    C.nLow v + C.nCall v = (C.script v).length := by
  have key : ∀ s : List (A ⊕ Fin v),
      (s.filterMap Sum.getLeft?).length + (s.filterMap Sum.getRight?).length = s.length := by
    intro s
    induction s with
    | nil => rfl
    | cons x s ih =>
      cases x with
      | inl a =>
        simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, List.length_cons]
        omega
      | inr w =>
        simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.length_cons]
        omega
  exact key _

@[blueprint "lem:block-count-card"
  (statement := /-- The number of blocks of the certificate with root $r$ is the number of
    blocks $v\le r$. -/)]
theorem blockCount_eq_card (C : BlockCert A n) (r : Fin n) :
    C.blockCount r = (Finset.Iic r).card := by
  rw [Fin.card_Iic]
  rfl

@[blueprint "lem:flat-len-eq"
  (statement := /-- \emph{Length of the unfolding.}
    \[
      L_{\mathrm{flat}}(v)=n_{\mathrm{lo}}(v)
        +\sum_{\operatorname{call}(w)\in c_v}L_{\mathrm{flat}}(w),
    \]
    where the sum runs over the calls of the local script $c_v$ with multiplicity: a block
    is paid for at every call. -/)]
theorem flatLen_eq (C : BlockCert A n) (v : Fin n) :
    C.flatLen v = C.nLow v +
      ((C.calls v).map fun w => C.flatLen (Fin.castLE v.is_lt.le w)).sum := by
  /-- Step 1. For every script $s$ and every assignment $u$ of words to the calls, the word
  obtained from $s$ by replacing each call $\operatorname{call}(w)$ by $u(w)$ has length
  $n_{\mathrm{lo}}(s)+\sum_{\operatorname{call}(w)\in s}|u(w)|$: induction on $s$. -/
  have key : ∀ (u : Fin v → List A) (s : List (A ⊕ Fin v)),
      (s.flatMap (Sum.elim (fun a => [a]) u)).length =
        (s.filterMap Sum.getLeft?).length +
          ((s.filterMap Sum.getRight?).map fun w => (u w).length).sum := by
    intro u s
    induction s with
    | nil => rfl
    | cons x s ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      cases x with
      | inl a =>
        simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, Sum.elim_inl,
          List.length_cons, List.length_nil]
        omega
      | inr w =>
        simp only [List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, Sum.elim_inr,
          List.map_cons, List.sum_cons]
        omega
  /-- Step 2. Apply Step 1 to $s=c_v$ and $u(w)=\operatorname{Unf}(w)$, using the unfolding
  equation. -/
  rw [flatLen, unf_eq, key]
  rfl

end BlockCert

/-! ### The flat system and the local verifier -/

namespace GoalSystem

variable {G A : Type*}

@[blueprint "lem:flat-run-fail"
  (statement := /-- The failure state of the flat system is absorbing: every run from it
    ends in the failure state. -/)]
theorem flat_run_fail (Γ : GoalSystem G A) (as : List A) : Γ.flat.run none as = none := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [VerifierSystem.run_cons]
    exact ih

@[blueprint "lem:flat-run-frame"
  (statement := /-- \emph{Frame property of the flat system.} If the run of the actions
    $a_1\cdots a_k$ from the stack of goals $\gamma$ does not fail and ends in the stack
    $\gamma'$, then for every stack $\rho$ the run of $a_1\cdots a_k$ from $\gamma\rho$ ends
    in $\gamma'\rho$. (The hypothesis is needed: a run that fails on the empty stack may
    continue when further goals are available.) -/)]
theorem flat_run_frame (Γ : GoalSystem G A) (as : List A) {gs gs' : List G}
    (h : Γ.flat.run (some gs) as = some gs') (rest : List G) :
    Γ.flat.run (some (gs ++ rest)) as = some (gs' ++ rest) := by
  /-- Induction on the list of actions, for all stacks $\gamma$. The empty list is clear. -/
  induction as generalizing gs with
  | nil =>
    rw [VerifierSystem.run_nil] at h ⊢
    rw [Option.some.inj h]
  | cons a as ih =>
    rw [VerifierSystem.run_cons] at h ⊢
    cases gs with
    | nil =>
      /-- If $\gamma$ is empty the first step fails, and so does the run, contradicting the
      hypothesis. -/
      have h0 : Γ.flat.step (some []) a = none := rfl
      rw [h0, flat_run_fail] at h
      cases h
    | cons g t =>
      /-- If $\gamma=g\,\tau$, the first action acts on $g$ in both runs. If it is invalid
      for $g$ the run from $\gamma$ fails, a contradiction. Otherwise $g$ is replaced by its
      subgoals $\sigma$ in both runs, and the induction hypothesis applies to the stack
      $\sigma\tau$. -/
      have h1 : ∀ r : List G,
          Γ.flat.step (some (g :: r)) a = (Γ.expand g a).map (· ++ r) := fun _ => rfl
      rw [List.cons_append, h1]
      rw [h1] at h
      revert h
      cases Γ.expand g a with
      | none =>
        intro h
        change Γ.flat.run none as = some gs' at h
        rw [flat_run_fail] at h
        cases h
      | some sub =>
        intro h
        change Γ.flat.run (some (sub ++ t)) as = some gs' at h
        change Γ.flat.run (some (sub ++ (t ++ rest))) as = some (gs' ++ rest)
        rw [← List.append_assoc]
        exact ih h

variable [DecidableEq G] {K : Type*}

@[blueprint "lem:local-step-inl"
  (statement := /-- In the local verifier a low-level action acts as in the flat system. -/)]
theorem localSystem_step_inl (Γ : GoalSystem G A) (iface : K → G) (x : Option (List G))
    (a : A) : (Γ.localSystem iface).step x (Sum.inl a) = Γ.flat.step x a :=
  rfl

@[blueprint "lem:local-step-call"
  (statement := /-- In the local verifier the call of a block $w$ discharges the first open
    goal when it is the interface $\lambda(w)$:
    the stack $\lambda(w)\,\rho$ becomes $\rho$. -/)]
theorem localSystem_step_call (Γ : GoalSystem G A) (iface : K → G) (w : K)
    (rest : List G) :
    (Γ.localSystem iface).step (some (iface w :: rest)) (Sum.inr w) = some rest := by
  change (if iface w = iface w then some rest else none) = some rest
  exact ite_eq_left rfl

@[blueprint "lem:local-run-fail"
  (statement := /-- The failure state of the local verifier is absorbing. -/)]
theorem localSystem_run_fail (Γ : GoalSystem G A) (iface : K → G) (s : List (A ⊕ K)) :
    (Γ.localSystem iface).run none s = none := by
  induction s with
  | nil => rfl
  | cons y s ih =>
    rw [VerifierSystem.run_cons]
    cases y with
    | inl a => exact ih
    | inr w => exact ih

@[blueprint "lem:local-run-unfold"
  (statement := /-- \emph{Simulation of the local verifier by the flat system.} Let every
    callable block $w$ have a word $u(w)$ of low-level actions that proves its interface in
    the flat system in every context: the run of $u(w)$ from $\lambda(w)\,\rho$ ends in
    $\rho$, for every stack $\rho$. If the run of a script $s$ in the local verifier from a
    state $x$ does not fail and ends in the stack $\gamma$, then the flat run from $x$ of the
    word obtained from $s$ by replacing every $\operatorname{call}(w)$ by $u(w)$ ends in
    $\gamma$. -/)]
theorem flat_run_of_local_run (Γ : GoalSystem G A) (iface : K → G) (u : K → List A)
    (hu : ∀ (w : K) (rest : List G), Γ.flat.run (some (iface w :: rest)) (u w) = some rest)
    (s : List (A ⊕ K)) {x : Option (List G)} {gs : List G}
    (h : (Γ.localSystem iface).run x s = some gs) :
    Γ.flat.run x (s.flatMap (Sum.elim (fun a => [a]) u)) = some gs := by
  have happ : ∀ (y : Option (List G)) (l₁ l₂ : List A),
      Γ.flat.run y (l₁ ++ l₂) = Γ.flat.run (Γ.flat.run y l₁) l₂ :=
    fun _ _ _ => List.foldl_append
  /-- Induction on the script $s$, for all states $x$. The empty script is clear. -/
  induction s generalizing x with
  | nil => exact h
  | cons y s ih =>
    rw [VerifierSystem.run_cons] at h
    rw [List.flatMap_cons, happ]
    cases y with
    | inl a =>
      /-- A low-level action is one step of both systems, with the same effect. -/
      exact ih h
    | inr w =>
      /-- A call of $w$: since the local run does not fail, the state is a stack
      $\lambda(w)\,\rho$ and the local step leads to $\rho$. The flat run of $u(w)$ from
      $\lambda(w)\,\rho$ also ends in $\rho$ by the hypothesis on $u$, and the induction
      hypothesis applies to the rest of the script. -/
      rw [Sum.elim_inr]
      cases x with
      | none =>
        have h0 : (Γ.localSystem iface).step none (Sum.inr w) = none := rfl
        rw [h0, localSystem_run_fail] at h
        cases h
      | some l =>
        cases l with
        | nil =>
          have h0 : (Γ.localSystem iface).step (some []) (Sum.inr w) = none := rfl
          rw [h0, localSystem_run_fail] at h
          cases h
        | cons g rest =>
          by_cases hg : g = iface w
          · subst hg
            rw [localSystem_step_call] at h
            rw [hu]
            exact ih h
          · have h0 : (Γ.localSystem iface).step (some (g :: rest)) (Sum.inr w) = none := by
              change (if g = iface w then some rest else none) = none
              exact ite_eq_right hg
            rw [h0, localSystem_run_fail] at h
            cases h

end GoalSystem

/-! ### Unfolding soundness -/

section Soundness

variable {G A : Type*} [DecidableEq G] {n : ℕ}

@[blueprint "lem:unfolding-soundness"
  (statement := /-- \emph{Unfolding soundness.} Let $C=(c_v)_v$ be a high-level certificate
    with interfaces $\lambda$ over a goal system, and let every block $w\le v$ be locally
    valid. Then the unfolded word $\operatorname{Unf}(v)$ proves the interface $\lambda(v)$
    in the flat system, in every context: for every stack $\rho$ of further goals,
    \[
      F_{\mathrm{lo}}^{*}\bigl(\lambda(v)\,\rho,\ \operatorname{Unf}(v)\bigr)=\rho .
    \]
    The high-level layer adds no logical strength: a certificate that passes the local
    checks unfolds to an ordinary low-level proof. -/)]
theorem unfolding_sound (Γ : GoalSystem G A) (goalOf : Fin n → G) (C : BlockCert A n)
    (v : Fin n) (hC : ∀ w ≤ v, LocallyValid Γ goalOf C w) (rest : List G) :
    Γ.flat.run (some (goalOf v :: rest)) (C.unf v) = some rest := by
  /-- Strong induction on the block $v$ along the dependency order, for all stacks
  $\rho$. -/
  induction v using WellFoundedLT.induction generalizing rest with
  | ind v ih =>
    /-- Step 1. Every block $w$ called by $v$ satisfies $w<v$, and all blocks below $w$ are
    locally valid. By the induction hypothesis $\operatorname{Unf}(w)$ leads from
    $\lambda(w)\,\rho'$ to $\rho'$ for every stack $\rho'$. -/
    have hcall : ∀ (w : Fin v) (rest' : List G),
        Γ.flat.run (some (goalOf (Fin.castLE v.is_lt.le w) :: rest'))
          (C.unf (Fin.castLE v.is_lt.le w)) = some rest' := by
      intro w rest'
      have hlt : Fin.castLE v.is_lt.le w < v := w.is_lt
      exact ih _ hlt (fun w' hw' => hC w' (hw'.trans hlt.le)) rest'
    /-- Step 2. The block $v$ is locally valid: the local run of $c_v$ from the single goal
    $\lambda(v)$ ends in the empty stack. By the simulation lemma and the unfolding equation,
    the flat run of $\operatorname{Unf}(v)$ from the single goal $\lambda(v)$ ends in the
    empty stack. -/
    have hflat : Γ.flat.run (some [goalOf v]) (C.unf v) = some [] := by
      rw [C.unf_eq]
      exact Γ.flat_run_of_local_run (fun w : Fin v => goalOf (Fin.castLE v.is_lt.le w))
        (fun w : Fin v => C.unf (Fin.castLE v.is_lt.le w)) hcall (C.script v) (hC v le_rfl)
    /-- Step 3. By the frame property, the same run from $\lambda(v)\,\rho$ ends in
    $\rho$. -/
    exact Γ.flat_run_frame (C.unf v) hflat rest

@[blueprint "cor:unfolding-solved"
  (statement := /-- \emph{The unfolded certificate is accepted by the verifier.} If every
    block of a high-level certificate with root $r$ is locally valid, the low-level rollout
    $F_{\mathrm{lo}}^{*}(\lambda(r),\operatorname{Unf}(r))$ of the unfolded certificate from
    the root interface is the solved state (the empty stack). -/)]
theorem unfolding_run_eq (Γ : GoalSystem G A) (goalOf : Fin n → G) (C : BlockCert A n)
    (r : Fin n) (hC : ∀ w ≤ r, LocallyValid Γ goalOf C w) :
    Γ.flat.run (some [goalOf r]) (C.unf r) = some [] ∧
      Γ.flat.run (some [goalOf r]) (C.unf r) ∈ Γ.flat.solved := by
  have h := unfolding_sound Γ goalOf C r hC []
  refine ⟨h, ?_⟩
  rw [h]
  exact Set.mem_singleton _

@[blueprint "cor:unfolding-reach"
  (statement := /-- If every block of a high-level certificate with root $r$ is locally
    valid, the root interface is provable in the flat system within the flat length of the
    certificate: $\mathrm{Prov}_{L_{\mathrm{flat}}(r)}(\lambda(r))$. -/)]
theorem unfolding_reach (Γ : GoalSystem G A) (goalOf : Fin n → G) (C : BlockCert A n)
    (r : Fin n) (hC : ∀ w ≤ r, LocallyValid Γ goalOf C w) :
    Γ.flat.Reach (C.flatLen r) (some [goalOf r]) :=
  (Γ.flat.reach_iff_exists_run _ _).2
    ⟨C.unf r, le_rfl, (unfolding_run_eq Γ goalOf C r hC).2⟩

end Soundness

/-! ### The cut family -/

section CutFamily

open GoalSystem

@[blueprint "lem:cut-local-chain"
  (statement := /-- In the local verifier of the cut system, $i$ backward implication steps
    prove the goal $B_i$ (here $i=i'+1$ and the goal is \texttt{chain}~$i'$): the run from
    $B_i\,\rho$ ends in $\rho$. -/)]
theorem cut_local_run_chain {K : Type*} (iface : K → Fm) (i : ℕ) (rest : List Fm) :
    (cutSystem.localSystem iface).run (some (Fm.chain i :: rest))
      (List.replicate (i + 1) (Sum.inl CutAct.apply)) = some rest := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, VerifierSystem.run_cons]
    exact ih

@[blueprint "lem:cut-local-conj"
  (statement := /-- In the local verifier of the cut system, the script
    $\wedge R,\operatorname{call}(w),\operatorname{call}(w)$ proves the goal
    $\lambda(w)\wedge\lambda(w)$: the run from $(\lambda(w)\wedge\lambda(w))\,\rho$ ends in
    $\rho$. -/)]
theorem cut_local_run_conj {K : Type*} (iface : K → Fm) (w : K) (rest : List Fm) :
    (cutSystem.localSystem iface).run (some (Fm.conj (iface w) (iface w) :: rest))
      [Sum.inl CutAct.split, Sum.inr w, Sum.inr w] = some rest := by
  have h1 : (cutSystem.localSystem iface).step (some (Fm.conj (iface w) (iface w) :: rest))
      (Sum.inl CutAct.split) = some (iface w :: iface w :: rest) := rfl
  rw [VerifierSystem.run_cons, VerifierSystem.run_cons, VerifierSystem.run_cons,
    VerifierSystem.run_nil, h1, localSystem_step_call, localSystem_step_call]

@[blueprint "lem:cut-cert-valid"
  (statement := /-- Every block of the high-level certificate of the cut family is locally
    valid for the cut system and the interfaces $\lambda(v_j)=B^{(j)}$. -/)]
theorem cutCert_locallyValid (ℓ' d : ℕ) (v : Fin (d + 1)) :
    LocallyValid cutSystem (cutGoal ℓ' d) (cutCert ℓ' d) v := by
  obtain ⟨j, hj⟩ := v
  cases j with
  | zero =>
    /-- The block $v_0$: the chain proof of $B=B_\ell$. -/
    exact cut_local_run_chain _ ℓ' []
  | succ j =>
    /-- The block $v_{j+1}$: one conjunction step and two calls of $v_j$, whose interface is
    $B^{(j)}$, prove $B^{(j+1)}=B^{(j)}\wedge B^{(j)}$. -/
    exact cut_local_run_conj
      (fun w : Fin (j + 1) => cutGoal ℓ' d (Fin.castLE (Nat.le_of_lt hj) w)) (Fin.last j) []

@[blueprint "lem:cut-cert-lows"
  (statement := /-- The low-level symbols of the certificate of the cut family: the script
    of $v_0$ consists of $\ell=\ell'+1$ implication steps and calls no block; the script of
    $v_{j+1}$ consists of one conjunction step and two calls of $v_j$. -/)]
theorem cutCert_lows_calls (ℓ' d : ℕ) :
    (∀ h : 0 < d + 1, (cutCert ℓ' d).lows ⟨0, h⟩ = List.replicate (ℓ' + 1) CutAct.apply ∧
      (cutCert ℓ' d).calls ⟨0, h⟩ = []) ∧
    ∀ (j : ℕ) (h : j + 1 < d + 1), (cutCert ℓ' d).lows ⟨j + 1, h⟩ = [CutAct.split] ∧
      (cutCert ℓ' d).calls ⟨j + 1, h⟩ = [Fin.last j, Fin.last j] :=
  ⟨fun _ => ⟨List.filterMap_replicate_of_some rfl, List.filterMap_replicate_of_none rfl⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩

@[blueprint "lem:cut-cert-n-low"
  (statement := /-- $n_{\mathrm{lo}}(v_0)=\ell$ and $n_{\mathrm{call}}(v_0)=0$;
    $n_{\mathrm{lo}}(v_{j+1})=1$ and $n_{\mathrm{call}}(v_{j+1})=2$. -/)]
theorem cutCert_nLow_nCall (ℓ' d : ℕ) :
    (∀ h : 0 < d + 1, (cutCert ℓ' d).nLow ⟨0, h⟩ = ℓ' + 1 ∧
      (cutCert ℓ' d).nCall ⟨0, h⟩ = 0) ∧
    ∀ (j : ℕ) (h : j + 1 < d + 1), (cutCert ℓ' d).nLow ⟨j + 1, h⟩ = 1 ∧
      (cutCert ℓ' d).nCall ⟨j + 1, h⟩ = 2 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun j h => ⟨?_, ?_⟩⟩
  · rw [BlockCert.nLow, ((cutCert_lows_calls ℓ' d).1 h).1, List.length_replicate]
  · rw [BlockCert.nCall, ((cutCert_lows_calls ℓ' d).1 h).2, List.length_nil]
  · rfl
  · rfl

@[blueprint "lem:cut-cert-flat-len-rec"
  (statement := /-- The flat lengths of the blocks of the cut family satisfy
    $L_{\mathrm{flat}}(v_0)=\ell$ and
    $L_{\mathrm{flat}}(v_{j+1})=1+2L_{\mathrm{flat}}(v_j)$: unfolding copies the proof of
    $v_j$ twice. -/)]
theorem cutCert_flatLen_rec (ℓ' d : ℕ) :
    (∀ h : 0 < d + 1, (cutCert ℓ' d).flatLen ⟨0, h⟩ = ℓ' + 1) ∧
    ∀ (j : ℕ) (h : j + 1 < d + 1), (cutCert ℓ' d).flatLen ⟨j + 1, h⟩ =
      1 + 2 * (cutCert ℓ' d).flatLen ⟨j, Nat.lt_of_succ_lt h⟩ := by
  refine ⟨fun h => ?_, fun j h => ?_⟩
  · rw [BlockCert.flatLen_eq, ((cutCert_nLow_nCall ℓ' d).1 h).1,
      ((cutCert_lows_calls ℓ' d).1 h).2]
    rfl
  · rw [BlockCert.flatLen_eq, ((cutCert_nLow_nCall ℓ' d).2 j h).1,
      ((cutCert_lows_calls ℓ' d).2 j h).2]
    change 1 + ((cutCert ℓ' d).flatLen ⟨j, Nat.lt_of_succ_lt h⟩ +
      ((cutCert ℓ' d).flatLen ⟨j, Nat.lt_of_succ_lt h⟩ + 0)) = _
    omega

@[blueprint "lem:cut-cert-flat-len"
  (statement := /-- The flat length of the block $v_j$ of the cut family is
    $L_{\mathrm{flat}}(v_j)=2^j\ell+2^j-1$, i.e.\ $L_{\mathrm{flat}}(v_j)+1=2^j(\ell+1)$, and
    it equals the size $\mathrm{cost}(B^{(j)})$ of the tree-like proof of $B^{(j)}$. -/)]
theorem cutCert_flatLen (ℓ' d j : ℕ) (h : j < d + 1) :
    (cutCert ℓ' d).flatLen ⟨j, h⟩ + 1 = 2 ^ j * (ℓ' + 2) ∧
      (cutCert ℓ' d).flatLen ⟨j, h⟩ = (conjPow ℓ' j).cost := by
  induction j with
  | zero =>
    rw [(cutCert_flatLen_rec ℓ' d).1 h]
    exact ⟨by omega, rfl⟩
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.lt_of_succ_lt h)
    rw [(cutCert_flatLen_rec ℓ' d).2 j h]
    refine ⟨?_, ?_⟩
    · calc 1 + 2 * (cutCert ℓ' d).flatLen ⟨j, Nat.lt_of_succ_lt h⟩ + 1
          = 2 * ((cutCert ℓ' d).flatLen ⟨j, Nat.lt_of_succ_lt h⟩ + 1) := by ring
        _ = 2 ^ (j + 1) * (ℓ' + 2) := by rw [ih1]; ring
    · rw [ih2]
      change _ = 1 + (conjPow ℓ' j).cost + (conjPow ℓ' j).cost
      omega

@[blueprint "ex:two-m"
  (statement := /-- \emph{Decision counts of the cut family.} For the certificate of
    $B^{(d)}$ over a chain with $\ell$ links, with root $v_d$:
    \begin{itemize}
    \item the flat count is $L_{\mathrm{flat}}=2^d\ell+(2^d-1)$, i.e.\
      $L_{\mathrm{flat}}+1=2^d(\ell+1)$, and it equals $\mathrm{cost}(B^{(d)})$;
    \item the number of blocks is $L_{\mathrm{hi}}=d+1$;
    \item the terminal block has $n_{\mathrm{lo}}(v_0)=\ell$ low-level symbols (the paper's
      $L_{\mathrm{lo}}=\ell$), and counting also the $d$ conjunction steps of the other blocks
      the low-level count is $L_{\mathrm{lo}}=\ell+d$;
    \item the number of calls is $2d$.
    \end{itemize}
    Hence the hierarchical representation has $\ell+3d$ symbols in total, while
    $L_{\mathrm{flat}}+1=2^d(\ell+1)$: the ratio is exponential in the depth $d$. -/)]
theorem cutCert_counts (ℓ' d : ℕ) :
    (cutCert ℓ' d).flatLen (Fin.last d) + 1 = 2 ^ d * (ℓ' + 2) ∧
      (cutCert ℓ' d).flatLen (Fin.last d) = (conjPow ℓ' d).cost ∧
      (cutCert ℓ' d).blockCount (Fin.last d) = d + 1 ∧
      (cutCert ℓ' d).nLow 0 = ℓ' + 1 ∧
      (cutCert ℓ' d).lowCount (Fin.last d) = ℓ' + 1 + d ∧
      (cutCert ℓ' d).callCount (Fin.last d) = 2 * d ∧
      (cutCert ℓ' d).lowCount (Fin.last d) + (cutCert ℓ' d).callCount (Fin.last d) =
        ℓ' + 1 + 3 * d := by
  /-- Step 1. The flat count of the root is the case $j=d$ of the formula for
  $L_{\mathrm{flat}}(v_j)$. -/
  have hflat := cutCert_flatLen ℓ' d d (Nat.lt_succ_self d)
  /-- Step 2. The blocks below the root are all the $d+1$ blocks. Summing
  $n_{\mathrm{lo}}(v_0)=\ell$, $n_{\mathrm{lo}}(v_{j+1})=1$ and $n_{\mathrm{call}}(v_0)=0$,
  $n_{\mathrm{call}}(v_{j+1})=2$ over the blocks gives $\ell+d$ and $2d$. -/
  have hIic : Finset.Iic (Fin.last d) = Finset.univ := by
    rw [← Fin.top_eq_last, Finset.Iic_top]
  have h0 := (cutCert_nLow_nCall ℓ' d).1 (Nat.succ_pos d)
  have hs := (cutCert_nLow_nCall ℓ' d).2
  have hlow : (cutCert ℓ' d).lowCount (Fin.last d) = ℓ' + 1 + d := by
    rw [BlockCert.lowCount, hIic, Fin.sum_univ_succ]
    have e0 : (cutCert ℓ' d).nLow 0 = ℓ' + 1 := h0.1
    have es : ∀ i : Fin d, (cutCert ℓ' d).nLow i.succ = 1 := fun i =>
      (hs i.val (Nat.succ_lt_succ i.is_lt)).1
    rw [e0, Finset.sum_congr rfl fun i _ => es i]
    simp
  have hcall : (cutCert ℓ' d).callCount (Fin.last d) = 2 * d := by
    rw [BlockCert.callCount, hIic, Fin.sum_univ_succ]
    have e0 : (cutCert ℓ' d).nCall 0 = 0 := h0.2
    have es : ∀ i : Fin d, (cutCert ℓ' d).nCall i.succ = 2 := fun i =>
      (hs i.val (Nat.succ_lt_succ i.is_lt)).2
    rw [e0, Finset.sum_congr rfl fun i _ => es i]
    simp [mul_comm]
  exact ⟨hflat.1, hflat.2, rfl, h0.1, hlow, hcall, by rw [hlow, hcall]; ring⟩

@[blueprint "ex:two-m-numbers"
  (statement := /-- The numbers of the paper's example ($\ell=7$, $d=2$, target
    $(B\wedge B)\wedge(B\wedge B)$): $L_{\mathrm{hi}}=3$ blocks, $L_{\mathrm{lo}}=\ell=7$
    low-level decisions in the terminal block ($\ell+2=9$ with the two conjunction steps),
    and $L_{\mathrm{flat}}=4\ell+3=31$. -/)]
theorem cutCert_counts_seven_two :
    (cutCert 6 2).blockCount (Fin.last 2) = 3 ∧ (cutCert 6 2).nLow 0 = 7 ∧
      (cutCert 6 2).lowCount (Fin.last 2) = 9 ∧ (cutCert 6 2).flatLen (Fin.last 2) = 31 := by
  obtain ⟨h1, -, h3, h4, h5, -, -⟩ := cutCert_counts 6 2
  exact ⟨h3, h4, h5, by omega⟩

@[blueprint "cor:cut-cert-flat-proof"
  (statement := /-- \emph{The unfolded certificate of the cut family is a flat proof.} The
    unfolded word of the root block leads from the goal $B^{(d)}$ to the solved state of the
    flat system of the cut system. Hence $B^{(d)}$ is provable in the flat system within
    $L_{\mathrm{flat}}=2^d\ell+2^d-1$ verifier calls. -/)]
theorem cutCert_flat_reach (ℓ' d : ℕ) :
    cutSystem.flat.run (some [conjPow ℓ' d]) ((cutCert ℓ' d).unf (Fin.last d)) = some [] ∧
      cutSystem.flat.Reach ((cutCert ℓ' d).flatLen (Fin.last d)) (some [conjPow ℓ' d]) ∧
      cutSystem.flat.Reach (2 ^ d * (ℓ' + 2) - 1) (some [conjPow ℓ' d]) := by
  have hC : ∀ w ≤ Fin.last d, LocallyValid cutSystem (cutGoal ℓ' d) (cutCert ℓ' d) w :=
    fun w _ => cutCert_locallyValid ℓ' d w
  have hrun := (unfolding_run_eq cutSystem (cutGoal ℓ' d) (cutCert ℓ' d) (Fin.last d) hC).1
  have hreach := unfolding_reach cutSystem (cutGoal ℓ' d) (cutCert ℓ' d) (Fin.last d) hC
  have hlen : (cutCert ℓ' d).flatLen (Fin.last d) = 2 ^ d * (ℓ' + 2) - 1 := by
    have := (cutCert_counts ℓ' d).1
    omega
  refine ⟨hrun, hreach, ?_⟩
  rw [← hlen]
  exact hreach

end CutFamily

end LeanStatProve.Hier
