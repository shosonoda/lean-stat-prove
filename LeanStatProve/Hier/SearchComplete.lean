import LeanStatProve.Hier.Setting.GoalSystem

/-!
# Search completeness for exhaustive top-`k` search

`ass:search-complete` of the paper assumes that the search recovers a verified proof whenever
every teacher action lies in the corresponding student list. For exhaustive search of depth
`T` over the lists this is a theorem (`reachIn_of_run`), and the search fails only if some
teacher decision is omitted (`not_reachIn_subset_omitted`). The price is the number of
verifier calls, at most `∑ t ≤ T, k ^ t` (`card_searchPaths_le`).
-/

open Set

namespace LeanStatProve

namespace VerifierSystem

variable {X A : Type*}

@[blueprint "lem:reach-in-mono"
  (statement := /-- $\mathrm{Prov}^K_t$ is monotone in the budget and in the lists:
    if $t\le t'$ and $K(x)\subseteq K'(x)$ for all $x$ then
    $\mathrm{Prov}^K_t(x)\Rightarrow\mathrm{Prov}^{K'}_{t'}(x)$. -/)]
theorem ReachIn.mono (S : VerifierSystem X A) {K K' : X → Set A} (hK : ∀ x, K x ⊆ K' x)
    {t t' : ℕ} (ht : t ≤ t') {x : X} (h : S.ReachIn K t x) : S.ReachIn K' t' x := by
  /-- Induct on the original budget, generalizing the larger budget and the state. -/
  induction t generalizing t' x with
  | zero =>
      /-- With zero budget, reachability is just membership in the solved set. -/
      cases t' with
      | zero => exact h
      | succ t' => exact Or.inl h
  | succ t ih =>
      cases t' with
      | zero => exact (Nat.not_succ_le_zero t ht).elim
      | succ t' =>
          /-- Either stop at a solved state, or reuse the action and apply induction. -/
          rcases h with hx | ⟨a, ha, hreach⟩
          · exact Or.inl hx
          · exact Or.inr ⟨a, hK x ha, ih (Nat.le_of_succ_le_succ ht) hreach⟩

@[blueprint "lem:reach-in-univ"
  (statement := /-- With unrestricted lists, provability by search is budgeted provability:
    $\mathrm{Prov}^{\mathcal A}_t(x)\iff\mathrm{Prov}_t(x)$. In particular
    $\mathrm{Prov}^K_t(x)\Rightarrow\mathrm{Prov}_t(x)$ for all lists $K$. -/)]
theorem reachIn_univ_iff (S : VerifierSystem X A) (t : ℕ) (x : X) :
    S.ReachIn (fun _ => univ) t x ↔ S.Reach t x := by
  /-- Induct on the budget, generalizing the current state. -/
  induction t generalizing x with
  | zero =>
      rfl
  | succ t ih =>
      /-- The successor cases agree because unrestricted lists admit every action. -/
      constructor
      · intro h
        rcases h with hx | ⟨a, _, hreach⟩
        · exact Or.inl hx
        · exact Or.inr ⟨a, (ih (S.step x a)).mp hreach⟩
      · intro h
        rcases h with hx | ⟨a, hreach⟩
        · exact Or.inl hx
        · exact Or.inr ⟨a, Set.mem_univ a, (ih (S.step x a)).mpr hreach⟩

@[blueprint "thm:search-complete"
  (statement := /-- \emph{Search completeness} (the paper's Assumption~2, proved for
    exhaustive search). Let $a_1,\dots,a_L$ be a proof of $x$ with $L\le T$, i.e.\
    $F^*(x,a_1\cdots a_L)\in\mathsf G$. If every action lies in the list of the state at
    which it is played, $a_{i+1}\in K(F^*(x,a_1\cdots a_i))$ for all $i<L$, then
    $\mathrm{Prov}^K_T(x)$: exhaustive search of depth $T$ over the lists finds a proof. -/)]
theorem reachIn_of_run (S : VerifierSystem X A) (K : X → Set A) {T : ℕ} {x : X}
    (as : List A) (hlen : as.length ≤ T) (hsolved : S.run x as ∈ S.solved)
    (hK : ∀ i (hi : i < as.length), as[i] ∈ K (S.run x (as.take i))) :
    S.ReachIn K T x := by
  induction as generalizing x T with
  | nil =>
    /-- The empty run ends at `x`, which is therefore solved at every budget. -/
    have hx : x ∈ S.solved := hsolved
    cases T with
    | zero => exact hx
    | succ T => exact Or.inl hx
  | cons a as ih =>
    /-- A run containing an action cannot fit into a zero budget. -/
    cases T with
    | zero => simp at hlen
    | succ T =>
      /-- Play the first action, which belongs to the list at the initial state. -/
      have ha : a ∈ K x := by
        have h := hK 0 (by simp)
        simpa [VerifierSystem.run] using h
      refine Or.inr ⟨a, ha, ?_⟩
      /-- Apply the induction hypothesis to the remaining run and budget. -/
      apply ih
      · simpa using hlen
      · exact hsolved
      · intro i hi
        have h := hK (i + 1) (by simpa using Nat.succ_lt_succ hi)
        simpa [VerifierSystem.run, List.take_succ_cons] using h

@[blueprint "thm:search-fail-omitted"
  (statement := /-- \emph{Search fails only on an omission.} Let the teacher proof of the
    initial state $x_0(\omega)$ be the action list $a(\omega)$ of length at most $T$. Then
    \[
      \{\omega:\ \neg\,\mathrm{Prov}^K_T(x_0(\omega))\}
        \subseteq\{\omega:\ \exists i<L(\omega),\ A_i(\omega)\notin K(S_i(\omega))\},
    \]
    where $(S_i,A_i)$ is the decision process of the teacher proof. This is the hypothesis
    ``search completeness'' of the success guarantees. -/)]
theorem not_reachIn_subset_omitted {Ω : Type*} [Inhabited A] (S : VerifierSystem X A)
    (K : X → Set A) (T : ℕ) (x₀ : Ω → X) (as : Ω → List A)
    (hproof : ∀ ω, (as ω).length ≤ T ∧ S.run (x₀ ω) (as ω) ∈ S.solved) :
    {ω | ¬ S.ReachIn K T (x₀ ω)} ⊆ (S.proofProcess x₀ as).omitted K := by
  /-- Contrapose: if no teacher decision is omitted, search completeness applies. -/
  intro ω hω
  by_contra homitted
  apply hω
  refine reachIn_of_run S K (as ω) (hproof ω).1 (hproof ω).2 ?_
  intro i hi
  /-- A teacher action missing from its list would itself be an omitted decision. -/
  by_contra hmem
  apply homitted
  refine ⟨i, hi, ?_⟩
  change (as ω).getD i default ∉ K (S.run (x₀ ω) ((as ω).take i))
  simpa only [List.getD_eq_getElem _ _ hi] using hmem

@[blueprint "thm:search-cost"
  (statement := /-- \emph{Cost of exhaustive search.} If every list has at most $k$ elements,
    the action sequences of length $t$ that respect the lists (the nodes of depth $t$ of the
    search tree from $x$) number at most $k^t$. Hence exhaustive search of depth $T$ makes at
    most $\sum_{t\le T}k^t$ verifier calls. -/)]
theorem card_searchPaths_le [DecidableEq A] (S : VerifierSystem X A) (K : X → Finset A)
    {k : ℕ} (hk : ∀ x, (K x).card ≤ k) (x : X) (t : ℕ) :
    ∃ paths : Finset (List A), paths.card ≤ k ^ t ∧
      ∀ as : List A, as.length = t →
        (∀ i (hi : i < as.length), as[i] ∈ K (S.run x (as.take i))) → as ∈ paths := by
  induction t generalizing x with
  | zero =>
    /-- Depth `0`: the only sequence is the empty one. -/
    refine ⟨{[]}, by simp, ?_⟩
    intro as hlen _
    obtain rfl := List.length_eq_zero_iff.mp hlen
    simp
  | succ t ih =>
    /-- Depth `t + 1`: branch on the first action. -/
    choose P hP using ih
    refine ⟨(K x).biUnion fun a => (P (S.step x a)).image (a :: ·), ?_, ?_⟩
    · /-- The number of nodes is at most $\sum_{a \in K(x)} k^t \le k \cdot k^t$. -/
      calc ((K x).biUnion fun a => (P (S.step x a)).image (a :: ·)).card
          ≤ ∑ a ∈ K x, ((P (S.step x a)).image (a :: ·)).card := Finset.card_biUnion_le
        _ ≤ ∑ a ∈ K x, k ^ t := by
              apply Finset.sum_le_sum
              intro a _
              exact le_trans Finset.card_image_le (hP (S.step x a)).1
        _ = (K x).card * k ^ t := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        _ ≤ k * k ^ t := Nat.mul_le_mul_right _ (hk x)
        _ = k ^ (t + 1) := by rw [pow_succ, Nat.mul_comm]
    · /-- Every valid sequence of length `t + 1` is `a :: as'` with $a \in K(x)$ and `as'`
        valid from `S.step x a`. -/
      intro as hlen hvalid
      cases as with
      | nil => simp at hlen
      | cons a as' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have ha : a ∈ K x := by
          have h := hvalid 0 (by simp)
          simpa [VerifierSystem.run] using h
        have hvalid' : ∀ i (hi : i < as'.length),
            as'[i] ∈ K (S.run (S.step x a) (as'.take i)) := by
          intro i hi
          have h := hvalid (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ, List.take_succ_cons] at h
          simpa [VerifierSystem.run] using h
        exact Finset.mem_biUnion.mpr
          ⟨a, ha, Finset.mem_image.mpr ⟨as', (hP (S.step x a)).2 as' hlen hvalid', rfl⟩⟩

end VerifierSystem

end LeanStatProve
