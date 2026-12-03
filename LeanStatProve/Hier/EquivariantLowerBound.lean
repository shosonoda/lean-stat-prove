import LeanStatProve.Hier.Setting.Equivariant
import LeanStatProve.Hier.ContextSeparation

/-!
# The flat lower bound for permutation-equivariant learners

The lower bound `flat_exact_lower_bound` concerns flat provers whose list of actions at an
unseen state does not depend on the training data. Here it is extended to the flat learners
that treat flat states as opaque tokens (permutation-equivariant learners): their list at an
unseen state may depend on all the training data but, by symmetry, not on which unseen state
it is.

* `flat_blind_lower_bound`: for a balanced rule table `θ`, every state-blind flat prover that
  may try `B` actions at an unseen state succeeds with probability at most
  `N / n ^ m + B / K` over the training and test theorems (`flat_blind_le` is the version
  for an arbitrary rule table).
* `blind_separation`: the resulting sample threshold `(1 - δ - B / K) n ^ m ≤ N`.
* `equivariant_blind`: a permutation-equivariant learner gives the same list at all states
  that do not occur in its training data.
* `equivariant_succ_subset_blind`, `equivariant_lower_bound`: hence the flat prover of an
  equivariant learner is state-blind and obeys the same lower bound.
* `flatLearnerSucc_iff_reachIn`: the success event of the flat prover of a learner is success
  of exhaustive list search in the flat verifier system of the rule table.

In contrast to `flat_exact_lower_bound`, the rule table is fixed (not averaged) and the list
may depend on it: the randomness is that of the first block of the test theorem.
-/

namespace LeanStatProve.Hier

variable {J A : Type*}

/-! ### Counting -/

@[blueprint "lem:frac-coord-le"
  (statement := /-- For a predicate $p$ on a finite type $\alpha$, a finite index type
    $\iota$ and $i_0\in\iota$, the uniform probability on $\alpha^\iota$ that the coordinate
    $i_0$ satisfies $p$ is at most $\mathrm{frac}(p)$ (a coordinate of a uniform point is
    uniform). -/)]
theorem frac_coord_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (i₀ : ι)
    (p : α → Prop) : frac (fun x : ι → α => p (x i₀)) ≤ frac p := by
  have h1 : frac (fun x : ι → α => p (x i₀)) =
      frac (fun q : α × ({j // j ≠ i₀} → α) => p q.1) :=
    frac_comp_equiv (Equiv.funSplitAt i₀ α) (fun q => p q.1)
  rw [h1]
  exact frac_le_of_forall_snd (frac_nonneg p) fun _ => le_rfl

@[blueprint "lem:balanced-card-filter"
  (statement := /-- For a balanced rule table $\theta:\mathcal J\to\mathcal A$ and a set $D$
    of actions, $|\{j:\theta(j)\in D\}|\cdot|\mathcal A|=|D|\cdot|\mathcal J|$. -/)]
theorem IsBalanced.card_filter_mul [Fintype J] [Fintype A] [DecidableEq A] {θ : J → A}
    (hθ : IsBalanced θ) (D : Finset A) :
    (Finset.univ.filter fun j : J => θ j ∈ D).card * Fintype.card A
      = D.card * Fintype.card J := by
  /-- Step 1. Split the block types $j$ with $\theta(j)\in D$ according to the value
  $a=\theta(j)\in D$: $|\{j:\theta(j)\in D\}|=\sum_{a\in D}|\theta^{-1}(a)|$. -/
  have h1 : (Finset.univ.filter fun j : J => θ j ∈ D).card
      = ∑ a ∈ D, (Finset.univ.filter fun j : J => θ j = a).card := by
    refine (Finset.card_eq_sum_card_fiberwise (f := θ) (t := D) fun j hj => ?_).trans
      (Finset.sum_congr rfl fun a ha => ?_)
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ ha, h⟩⟩
  /-- Step 2. By balancedness each summand satisfies
  $|\theta^{-1}(a)|\cdot|\mathcal A|=|\mathcal J|$; sum over $a\in D$. -/
  have h2 : ∀ a ∈ D, (Finset.univ.filter fun j : J => θ j = a).card * Fintype.card A
      = Fintype.card J := by
    intro a _
    have h := hθ a
    rwa [Fintype.card_subtype] at h
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]

@[blueprint "lem:balanced-frac-mem"
  (statement := /-- For a balanced rule table $\theta$ on a nonempty set $\mathcal J$ of
    block types and a set $D$ of actions, the action $\theta(j)$ of a uniform block type $j$
    lies in $D$ with probability $|D|/|\mathcal A|$: it is uniform on $\mathcal A$. -/)]
theorem IsBalanced.frac_mem [Fintype J] [Nonempty J] [Fintype A] [DecidableEq A] {θ : J → A}
    (hθ : IsBalanced θ) (D : Finset A) :
    frac (fun j : J => θ j ∈ D) = (D.card : ℝ) / Fintype.card A := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := J)).ne'
  have hA : Nonempty A := Nonempty.map θ inferInstance
  have hK : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := A)).ne'
  rw [frac_eq_card_filter, div_eq_div_iff hn hK]
  exact_mod_cast hθ.card_filter_mul D

@[blueprint "lem:balanced-frac-mem-le"
  (statement := /-- For a balanced rule table $\theta$ and a set $D$ of actions,
    $\mathbb P_j(\theta(j)\in D)\le|D|/|\mathcal A|$ for a uniform block type $j$ (also when
    there is no block type, in which case the left-hand side is $0$). -/)]
theorem IsBalanced.frac_mem_le [Fintype J] [Fintype A] [DecidableEq A] {θ : J → A}
    (hθ : IsBalanced θ) (D : Finset A) :
    frac (fun j : J => θ j ∈ D) ≤ (D.card : ℝ) / Fintype.card A := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have h0 : frac (fun j : J => θ j ∈ D) = 0 := by
      rw [frac_eq_card_filter, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
        Nat.cast_zero, zero_div]
    rw [h0]
    positivity
  · exact (hθ.frac_mem D).le

@[blueprint "lem:balanced-of-bijective"
  (statement := /-- A bijective rule table (every action is the answer for exactly one block
    type, $K=n$) is balanced. -/)]
theorem isBalanced_of_bijective [Fintype J] [Fintype A] [DecidableEq A] {θ : J → A}
    (hθ : Function.Bijective θ) : IsBalanced θ := by
  intro a
  obtain ⟨j₀, hj₀⟩ := hθ.2 a
  have h1 : Fintype.card {j // θ j = a} = 1 :=
    Fintype.card_eq_one_iff.mpr
      ⟨⟨j₀, hj₀⟩, fun y => Subtype.ext (hθ.1 (y.2.trans hj₀.symm))⟩
  rw [h1, one_mul]
  exact (Fintype.card_of_bijective hθ).symm

/-! ### State-blind flat provers -/

@[blueprint "lem:flat-blind-succ-first"
  (statement := /-- Let $m\ge 1$. If the state-blind flat prover with lists $d$ succeeds on
    the test theorem $x$ (the event \texttt{FlatBlindSucc}), then either $x$ is one of the
    training theorems or $\theta(x_0)\in d(\theta,x^{(1)},\dots,x^{(N)})$. Indeed, for fixed
    training data the event is that of a flat exact-match prover with a constant default
    list, whose initial state is the whole theorem $x$. -/)]
theorem FlatBlindSucc.first {m N : ℕ} (hm : 0 < m)
    {d : (J → A) → (Fin N → Fin m → J) → Finset A} {θ : J → A} {xs : Fin N → Fin m → J}
    {x : Fin m → J} (h : FlatBlindSucc d θ xs x) :
    (∃ n, xs n = x) ∨ θ (x ⟨0, hm⟩) ∈ d θ xs :=
  FlatExactSucc.first (d := fun _ => d θ xs) hm h

@[blueprint "lem:context-flat-blind-general"
  (statement := /-- \emph{Lower bound for state-blind flat provers, arbitrary rule table.}
    Let $m\ge 1$, let $\theta$ be a rule table, and let the $N$ training theorems and the
    test theorem be independent and uniform on $\mathcal J^m$, $n=|\mathcal J|$. If for
    every training sample the list $D=d(\theta,x^{(1)},\dots,x^{(N)})$ satisfies
    $\mathbb P_j(\theta(j)\in D)\le c$ for a uniform block type $j$, then
    \[
      \mathbb P(\text{the state-blind flat prover succeeds})\le\frac{N}{n^m}+c .
    \]
    For lists of at most $B$ actions the best constant $c$ is the total frequency of the $B$
    most frequent actions of $\theta$. -/)]
theorem flat_blind_le [Fintype J] {m N : ℕ} (hm : 0 < m) (θ : J → A)
    (d : (J → A) → (Fin N → Fin m → J) → Finset A) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ xs, frac (fun j : J => θ j ∈ d θ xs) ≤ c) :
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => FlatBlindSucc d θ p.1 p.2)
      ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m + c := by
  have hc1 : (0 : ℝ) ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m := by positivity
  /-- Step 1. The test theorem $x$ is one of the $N$ training theorems with probability at
  most $N/n^m$: for fixed training theorems, at most $N$ of the $n^m$ values of $x$
  qualify. -/
  have h1 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => ∃ n, p.1 n = p.2)
      ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m := by
    refine frac_le_of_forall_fst hc1 fun xs => ?_
    have h := frac_exists_eq_le (xs : Fin N → Fin m → J)
    have hX : Fintype.card (Fin m → J) = Fintype.card J ^ m := by simp
    rw [hX, Nat.cast_pow] at h
    exact h
  /-- Step 2. The list of the prover contains $\theta(x_0)$ with probability at most $c$:
  for fixed training theorems the list $D=d(\theta,x^{(1)},\dots,x^{(N)})$ is fixed, and the
  first block type $x_0$ of the uniform test theorem is uniform on $\mathcal J$, so that
  $\mathbb P_x(\theta(x_0)\in D)\le\mathbb P_j(\theta(j)\in D)\le c$. -/
  have h2 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => θ (p.2 ⟨0, hm⟩) ∈ d θ p.1)
      ≤ c := by
    refine frac_le_of_forall_fst hc fun xs => ?_
    exact (frac_coord_le (⟨0, hm⟩ : Fin m) (fun j : J => θ j ∈ d θ xs)).trans (hd xs)
  /-- Step 3. Success requires one of the two events at the initial state (position $0$),
  so the union bound gives the claim. -/
  have h3 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => FlatBlindSucc d θ p.1 p.2)
      ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
        (∃ n, p.1 n = p.2) ∨ θ (p.2 ⟨0, hm⟩) ∈ d θ p.1) :=
    frac_mono fun p hp => FlatBlindSucc.first hm hp
  have h4 := frac_or_le
    (fun p : (Fin N → Fin m → J) × (Fin m → J) => ∃ n, p.1 n = p.2)
    (fun p : (Fin N → Fin m → J) × (Fin m → J) => θ (p.2 ⟨0, hm⟩) ∈ d θ p.1)
  exact h3.trans (h4.trans (add_le_add h1 h2))

@[blueprint "thm:context-flat-blind"
  (statement := /-- \emph{Lower bound for state-blind flat provers.} Let $m\ge 1$, let
    $\theta$ be a balanced rule table, and let the $N$ training theorems and the test
    theorem be independent and uniform on $\mathcal J^m$. For every family of lists $d$,
    which may depend on the rule table and on the training theorems, with
    $|d(\theta,x^{(1)},\dots,x^{(N)})|\le B$,
    \[
      \mathbb P(\text{the state-blind flat prover succeeds})\le\frac{N}{n^m}+\frac{B}{K},
      \qquad n=|\mathcal J|,\ K=|\mathcal A| .
    \]
    Indeed the initial state of the test theorem is the theorem itself, which occurs among
    the training theorems with probability at most $N/n^m$; otherwise the prover must hit
    $\theta(x_0)$ with a list of at most $B$ actions chosen without knowing $x_0$, and
    $\theta(x_0)$ is uniform on $\mathcal A$ because $\theta$ is balanced. -/)]
theorem flat_blind_lower_bound [Fintype J] [Fintype A] [DecidableEq A] {m N B : ℕ}
    (hm : 0 < m) {θ : J → A} (hθ : IsBalanced θ)
    (d : (J → A) → (Fin N → Fin m → J) → Finset A) (hd : ∀ xs, (d θ xs).card ≤ B) :
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => FlatBlindSucc d θ p.1 p.2)
      ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m + (B : ℝ) / Fintype.card A := by
  have hc : (0 : ℝ) ≤ (B : ℝ) / Fintype.card A := by positivity
  /-- For fixed training theorems the list $D=d(\theta,x^{(1)},\dots,x^{(N)})$ has at most
  $B$ elements and, $\theta$ being balanced,
  $\mathbb P_j(\theta(j)\in D)=\sum_{a\in D}|\theta^{-1}(a)|/n=|D|/K\le B/K$. Apply the
  bound for an arbitrary rule table with $c=B/K$. -/
  refine flat_blind_le hm θ d hc fun xs => ?_
  refine (hθ.frac_mem_le (d θ xs)).trans ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast hd xs) (Nat.cast_nonneg _)

@[blueprint "thm:context-separation-blind"
  (statement := /-- \emph{Sample threshold for state-blind flat provers.} Let $m\ge 1$ and
    let $\theta$ be a balanced rule table, with $n=|\mathcal J|$ block types and
    $K=|\mathcal A|$ actions. If a state-blind flat prover with lists of at most $B$ actions
    succeeds with probability at least $1-\delta$ over the training and test theorems, then
    $N\ge(1-\delta-B/K)\,n^m$. -/)]
theorem blind_separation [Fintype J] [Fintype A] [DecidableEq A] {m N B : ℕ} (hm : 0 < m)
    {δ : ℝ} {θ : J → A} (hθ : IsBalanced θ)
    (d : (J → A) → (Fin N → Fin m → J) → Finset A) (hd : ∀ xs, (d θ xs).card ≤ B)
    (hsucc : 1 - δ ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
      FlatBlindSucc d θ p.1 p.2)) :
    (1 - δ - (B : ℝ) / Fintype.card A) * (Fintype.card J : ℝ) ^ m ≤ N := by
  /-- By the lower bound, $1-\delta\le N/n^m+B/K$; multiply by $n^m$ (if $n=0$ the claim
  reads $0\le N$). -/
  have hub := flat_blind_lower_bound hm hθ d hd
  rcases Nat.eq_zero_or_pos (Fintype.card J) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_pow hm.ne', mul_zero]
    exact Nat.cast_nonneg N
  · have hpow : (0 : ℝ) < (Fintype.card J : ℝ) ^ m := pow_pos (by exact_mod_cast hpos) m
    have h1 : 1 - δ - (B : ℝ) / Fintype.card A ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m := by
      linarith
    exact (le_div_iff₀ hpow).mp h1

/-! ### Equivariance gives state-blindness -/

@[blueprint "lem:equivariant-blind"
  (statement := /-- \emph{An equivariant learner is state-blind.} Let $L$ be a
    permutation-equivariant learner on a state space $\mathcal Z$ and $D$ a finite set of
    state--action pairs. If the states $z$ and $z'$ do not occur in $D$ (as first
    components), then $L(D,z)=L(D,z')$: the list at an unseen state depends on the data
    only. -/)]
theorem equivariant_blind {Z : Type*} [DecidableEq Z] {L : Finset (Z × A) → Z → Finset A}
    (hL : IsEquivariant L) (D : Finset (Z × A)) {z z' : Z} (hz : ∀ p ∈ D, p.1 ≠ z)
    (hz' : ∀ p ∈ D, p.1 ≠ z') : L D z = L D z' := by
  /-- Step 1. The transposition $\sigma=(z\ z')$ fixes every state occurring in $D$, hence
  $\sigma D=D$. -/
  have hfix : ∀ p ∈ D,
      (Equiv.prodCongr (Equiv.swap z z') (Equiv.refl A)).toEmbedding p = p := by
    intro p hp
    exact Prod.ext (Equiv.swap_apply_of_ne_of_ne (hz p hp) (hz' p hp)) rfl
  have hmap : D.map (Equiv.prodCongr (Equiv.swap z z') (Equiv.refl A)).toEmbedding = D := by
    ext p
    rw [Finset.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hfix q hq]
      exact hq
    · intro hp
      exact ⟨p, hp, hfix p hp⟩
  /-- Step 2. Equivariance for $\sigma$ at the query $z$ reads
  $L(\sigma D,\sigma z)=L(D,z)$, where $\sigma D=D$ and $\sigma z=z'$. -/
  have h := hL (Equiv.swap z z') D z
  rw [hmap, Equiv.swap_apply_left] at h
  exact h.symm

/-! ### Equivariant learners on flat states -/

@[blueprint "lem:suffix-ne-nil"
  (statement := /-- A flat state $(x_i,\dots,x_{m-1})$, $i<m$, of a theorem is a nonempty
    list: it has length $m-i\ge 1$. -/)]
theorem suffix_ne_nil {m : ℕ} (x : Fin m → J) (i : Fin m) : suffix x i ≠ [] := by
  intro h
  have h' : (List.ofFn x).drop i = [] := h
  have hlen := congrArg List.length h'
  simp only [List.length_drop, List.length_ofFn, List.length_nil] at hlen
  have := i.isLt
  omega

@[blueprint "lem:mem-flat-data"
  (statement := /-- A state--action pair belongs to the training data of a flat learner if
    and only if it is the pair $\bigl((x^{(n)}_j,\dots,x^{(n)}_{m-1}),\theta(x^{(n)}_j)\bigr)$
    of some position $j$ of some training theorem $x^{(n)}$. -/)]
theorem mem_flatData [DecidableEq J] [DecidableEq A] {m N : ℕ} {θ : J → A}
    {xs : Fin N → Fin m → J} {p : List J × A} :
    p ∈ flatData θ xs ↔ ∃ n j, (suffix (xs n) j, θ (xs n j)) = p := by
  unfold flatData
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, -, hq⟩
    exact ⟨q.1, q.2, hq⟩
  · rintro ⟨n, j, hq⟩
    exact ⟨(n, j), Finset.mem_univ _, hq⟩

@[blueprint "lem:equivariant-succ-subset-blind"
  (statement := /-- \emph{The flat prover of an equivariant learner is state-blind.} Let $L$
    be a permutation-equivariant learner on flat states and $D$ the state--action pairs of
    the teacher's proofs of the training theorems. If the flat prover of $L$ proves the test
    theorem $x$, then the event \texttt{FlatBlindSucc} holds for the lists
    $d(\theta,x^{(1)},\dots,x^{(N)}):=L(D,())$, the list of $L$ at the empty stack of goals.
    Indeed the empty stack is never a state of a proof at which an action is taken, so at
    every state $s$ of $x$ that did not occur in training $L(D,s)=L(D,())$. -/)]
theorem equivariant_succ_subset_blind [DecidableEq J] [DecidableEq A] {m N : ℕ}
    {L : Finset (List J × A) → List J → Finset A} (hL : IsEquivariant L) {θ : J → A}
    {xs : Fin N → Fin m → J} {x : Fin m → J} (h : FlatLearnerSucc L θ xs x) :
    FlatBlindSucc (fun θ' xs' => L (flatData θ' xs') []) θ xs x := by
  intro i
  by_cases hseen : ∃ n j, suffix (xs n) j = suffix x i
  · /-- If the state $s_i=(x_i,\dots,x_{m-1})$ occurred in training there is nothing to
    prove. -/
    exact Or.inl hseen
  · right
    /-- Otherwise neither $s_i$ nor the empty stack is the state of a pair of the training
    data $D$ (the states of $D$ are flat states of training theorems, which are nonempty
    lists). -/
    have hne : ∀ p ∈ flatData θ xs, p.1 ≠ suffix x i := by
      intro p hp hpe
      obtain ⟨n, j, rfl⟩ := mem_flatData.mp hp
      exact hseen ⟨n, j, hpe⟩
    have hnil : ∀ p ∈ flatData θ xs, p.1 ≠ [] := by
      intro p hp hpe
      obtain ⟨n, j, rfl⟩ := mem_flatData.mp hp
      exact suffix_ne_nil (xs n) j hpe
    /-- Hence $L(D,s_i)=L(D,())$ by state-blindness of equivariant learners, and
    $\theta(x_i)\in L(D,s_i)$ because the prover succeeds at position $i$. -/
    have heq := equivariant_blind hL (flatData θ xs) hne hnil
    have hi : θ (x i) ∈ L (flatData θ xs) (suffix x i) := h i
    rw [heq] at hi
    exact hi

@[blueprint "thm:context-flat-equivariant"
  (statement := /-- \emph{Lower bound for permutation-equivariant flat learners.} Let
    $m\ge 1$, let $\theta$ be a balanced rule table, and let the $N$ training theorems and
    the test theorem be independent and uniform on $\mathcal J^m$. For every
    permutation-equivariant learner $L$ on flat states whose lists have at most $B$
    actions, trained on the state--action pairs of the teacher's proofs of the training
    theorems,
    \[
      \mathbb P(\text{the flat prover of }L\text{ proves the test theorem})
        \le\frac{N}{n^m}+\frac{B}{K},\qquad n=|\mathcal J|,\ K=|\mathcal A| .
    \] -/)]
theorem equivariant_lower_bound [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    {m N B : ℕ} (hm : 0 < m) {θ : J → A} (hθ : IsBalanced θ)
    {L : Finset (List J × A) → List J → Finset A} (hL : IsEquivariant L)
    (hB : ∀ D z, (L D z).card ≤ B) :
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => FlatLearnerSucc L θ p.1 p.2)
      ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m + (B : ℝ) / Fintype.card A := by
  /-- Step 1. The success event of the flat prover of $L$ is contained in the success event
  of the state-blind flat prover with the lists $L(D,())$. -/
  have h1 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => FlatLearnerSucc L θ p.1 p.2)
      ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
        FlatBlindSucc (fun θ' xs' => L (flatData θ' xs') []) θ p.1 p.2) :=
    frac_mono fun _ hp => equivariant_succ_subset_blind hL hp
  /-- Step 2. These lists have at most $B$ elements; apply the lower bound for state-blind
  flat provers. -/
  exact h1.trans (flat_blind_lower_bound hm hθ (fun θ' xs' => L (flatData θ' xs') [])
    fun _ => hB _ _)

@[blueprint "lem:flat-learner-succ-reach-in"
  (statement := /-- The success event of the flat prover of a learner $L$ is success of
    exhaustive list search: with $D$ the training data, list search with the lists
    $K(s)=L(D,s)$ proves the theorem $x$ in the flat system of the rule table $\theta$
    within $T\ge m$ steps if and only if $\theta(x_i)\in L(D,(x_i,\dots,x_{m-1}))$ for all
    $i$. -/)]
theorem flatLearnerSucc_iff_reachIn [DecidableEq J] [DecidableEq A] {m N T : ℕ} (hT : m ≤ T)
    (L : Finset (List J × A) → List J → Finset A) (θ : J → A) (xs : Fin N → Fin m → J)
    (x : Fin m → J) :
    FlatLearnerSucc L θ xs x ↔
      (tableSystem θ).flat.ReachIn
        (fun s : Option (List J) => (L (flatData θ xs) (s.getD []) : Set A)) T
        (some (List.ofFn x)) := by
  rw [tableSystem_reachIn_iff θ _ hT x]
  refine forall_congr' fun i => ?_
  exact Finset.mem_coe.symm

end LeanStatProve.Hier
