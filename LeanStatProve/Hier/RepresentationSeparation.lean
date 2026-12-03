import LeanStatProve.Hier.Setting.Representation
import LeanStatProve.Hier.EquivariantLowerBound

/-!
# A hierarchy of representations between the flat and the block-local learner

The family is the rule-table family of `LeanStatProve.Hier.Setting.Context`. A learner on a
representation `φ` of the flat state sees the training pairs and the query state through `φ`
only (`LeanStatProve.Hier.Setting.Representation`), and it is permutation-equivariant when it
treats the values of `φ` as opaque tokens.

* `rep_equivariant_lower_bound`: for every representation `φ`, every equivariant learner on
  `φ` with lists of at most `B` actions and every balanced rule table,
  `P(success) ≤ P(the representation of the initial state occurred in training) + B / K`.
* `window_lower_bound`: on the window of the first `c` goals, `1 ≤ c ≤ m`, this is at most
  `N (m - c + 1) / n ^ c + B / K`.
* `posWindow_lower_bound`: on the window together with the position it is at most
  `N / n ^ c + B / K`.
* `memLearner_isEquivariant`, `memLearner_card_le_one`, `RepSeen.memLearner_succ`: the
  memorizing learner is an equivariant learner with lists of at most one action, and its
  prover proves every theorem whose states all occurred in training (if the representation
  determines the first goal).
* `posWindow_upper_bound`, `window_mem_failure_le`: the memorizing learner on either window
  representation fails with probability at most `m (1 - n ^ (-c)) ^ N ≤ m exp (-N / n ^ c)`.
* `window_separation`: the resulting sample thresholds, between `(1 - δ - B / K) n ^ c /
  (m - c + 1)` and `n ^ c log (m / δ)` on windows, and between `(1 - δ - B / K) n ^ c` and
  `n ^ c log (m / δ)` on position-wise windows.
* `position_sharing_separation`: for `c = 1`, a learner that reads the active block and its
  position needs `(1 - δ - B / K) n` training theorems, where `(n / m) log (m / δ)` suffice
  for the block-local learner: sharing across positions is worth a factor `m` up to a
  logarithm.
* `repSeen_window_one_iff`, `repLearnerSucc_window_of_le`: `c = 1` is the block-local learner
  and `c ≥ m` is the flat learner of `LeanStatProve.Hier.EquivariantLowerBound`.
* `posWindow_one_mem_success`: the memorizing learner on (position, active block) succeeds
  with probability exactly `(1 - (1 - 1 / n) ^ N) ^ m`.
-/

open Set

namespace LeanStatProve.Hier

/-! ### Counting -/

section Frac

variable {α ι : Type*}

@[blueprint "lem:frac-false"
  (statement := /-- The impossible event has uniform probability $0$:
    $\mathrm{frac}(\bot)=0$. -/)]
theorem frac_false [Fintype α] : frac (fun _ : α => False) = 0 := by
  classical
  rw [frac_eq_card_filter, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]

@[blueprint "lem:frac-true"
  (statement := /-- On a nonempty finite type the sure event has uniform probability $1$:
    $\mathrm{frac}(\top)=1$. -/)]
theorem frac_true [Fintype α] [Nonempty α] : frac (fun _ : α => True) = 1 := by
  classical
  have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := α)).ne'
  rw [frac_eq_card_filter, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ,
    div_self hne]

@[blueprint "lem:frac-eq-point"
  (statement := /-- For a point $a_0$ of a finite type $\alpha$,
    $\mathrm{frac}(a=a_0)=1/|\alpha|$. -/)]
theorem frac_eq_point [Fintype α] (a₀ : α) :
    frac (fun a : α => a = a₀) = 1 / (Fintype.card α : ℝ) := by
  classical
  have h := frac_mem_finset ({a₀} : Finset α)
  simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one] at h
  exact h

@[blueprint "lem:frac-not"
  (statement := /-- \emph{Complement.} For a predicate $p$ on a nonempty finite type,
    $\mathrm{frac}(\neg p)=1-\mathrm{frac}(p)$. -/)]
theorem frac_not [Fintype α] [Nonempty α] (p : α → Prop) :
    frac (fun a => ¬ p a) = 1 - frac p := by
  classical
  have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := α)).ne'
  have h1 : ∀ a : α, ((if ¬ p a then (1 : ℝ) else 0) + if p a then (1 : ℝ) else 0) = 1 := by
    intro a
    by_cases h : p a <;> simp [h]
  have hsum : (∑ a : α, if ¬ p a then (1 : ℝ) else 0)
      = (Fintype.card α : ℝ) - ∑ a : α, if p a then (1 : ℝ) else 0 := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ => h1 a,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [frac_eq_sum, frac_eq_sum p, hsum, sub_div, div_self hne]

@[blueprint "lem:frac-forall-pi-dep"
  (statement := /-- \emph{Independence of coordinates, coordinate-dependent events.} For
    predicates $p_i$ ($i\in\iota$) on a finite type $\alpha$, the uniform probability on
    $\alpha^\iota$ that every coordinate $f_i$ satisfies $p_i$ is
    $\mathrm{frac}(\forall i,\ p_i(f_i))=\prod_{i\in\iota}\mathrm{frac}(p_i)$. -/)]
theorem frac_forall_pi_dep [Fintype α] [Fintype ι] [DecidableEq ι] (p : ι → α → Prop) :
    frac (fun f : ι → α => ∀ i, p i (f i)) = ∏ i, frac (p i) := by
  classical
  have hfilter : (Finset.univ.filter fun f : ι → α => ∀ i, p i (f i)) =
      Fintype.piFinset fun i : ι => Finset.univ.filter (p i) := by
    ext f
    simp [Fintype.mem_piFinset]
  have hfac : ∀ i : ι,
      frac (p i) = ((Finset.univ.filter (p i)).card : ℝ) / Fintype.card α :=
    fun i => frac_eq_card_filter (p i)
  rw [frac_eq_card_filter, hfilter, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (hfac i).symm

@[blueprint "lem:frac-agree-on"
  (statement := /-- For a set $S\subseteq\iota$ of coordinates and a point
    $g\in\alpha^\iota$ ($\alpha$ nonempty), a uniform point $f$ of $\alpha^\iota$ agrees
    with $g$ on $S$ with probability
    $\mathrm{frac}(\forall i\in S,\ f_i=g_i)=|\alpha|^{-|S|}$. -/)]
theorem frac_agree_on [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (g : ι → α) :
    frac (fun f : ι → α => ∀ i ∈ S, f i = g i) = (1 / (Fintype.card α : ℝ)) ^ S.card := by
  classical
  /-- The factor of a coordinate $i$ is $1/|\alpha|$ if $i\in S$ and $1$ otherwise. -/
  have hfac : ∀ i : ι, frac (fun a : α => i ∈ S → a = g i)
      = if i ∈ S then 1 / (Fintype.card α : ℝ) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · have e : (fun a : α => i ∈ S → a = g i) = fun a : α => a = g i :=
        funext fun a => propext ⟨fun h => h hi, fun h _ => h⟩
      rw [ite_eq_left hi, e, frac_eq_point]
    · have e : (fun a : α => i ∈ S → a = g i) = fun _ : α => True :=
        funext fun a => propext ⟨fun _ => trivial, fun _ h => absurd h hi⟩
      rw [ite_eq_right hi, e, frac_true]
  /-- By independence of the coordinates the probability is the product of the factors. -/
  calc frac (fun f : ι → α => ∀ i ∈ S, f i = g i)
      = ∏ i, frac (fun a : α => i ∈ S → a = g i) :=
        frac_forall_pi_dep (fun (i : ι) (a : α) => i ∈ S → a = g i)
    _ = ∏ i, (if i ∈ S then 1 / (Fintype.card α : ℝ) else 1) :=
        Finset.prod_congr rfl fun i _ => hfac i
    _ = (1 / (Fintype.card α : ℝ)) ^ S.card := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

end Frac

variable {J A : Type*}

/-! ### Flat states as lists -/

@[blueprint "lem:suffix-length"
  (statement := /-- The flat state $(x_i,\dots,x_{m-1})$ at position $i$ has $m-i$ goals. -/)]
theorem suffix_length {m : ℕ} (x : Fin m → J) (i : Fin m) : (suffix x i).length = m - i := by
  simp [suffix]

@[blueprint "lem:head-suffix"
  (statement := /-- The first goal of the flat state $(x_i,\dots,x_{m-1})$ is the block
    $x_i$. -/)]
theorem head?_suffix {m : ℕ} (x : Fin m → J) (i : Fin m) :
    (suffix x i).head? = some (x i) := by
  simp [suffix]

@[blueprint "lem:take-one-suffix"
  (statement := /-- The window of one goal of the flat state at position $i$ is the block
    $x_i$: $W_1(x_i,\dots,x_{m-1})=(x_i)$. -/)]
theorem take_one_suffix {m : ℕ} (x : Fin m → J) (i : Fin m) : (suffix x i).take 1 = [x i] := by
  have h := List.take_one (l := suffix x i)
  rw [head?_suffix] at h
  exact h

@[blueprint "lem:eq-of-take-ofFn-eq"
  (statement := /-- If two theorems $x,y\in\mathcal J^m$ have the same first $c$ blocks as
    lists, then $x_i=y_i$ for every $i<c$. -/)]
theorem eq_of_take_ofFn_eq {m c : ℕ} {x y : Fin m → J}
    (h : (List.ofFn x).take c = (List.ofFn y).take c) (i : Fin m) (hi : (i : ℕ) < c) :
    x i = y i := by
  have hx : ((List.ofFn x).take c)[(i : ℕ)]? = some (x i) := by
    simp [hi]
  have hy : ((List.ofFn y).take c)[(i : ℕ)]? = some (y i) := by
    simp [hi]
  rw [h, hy] at hx
  exact (Option.some.inj hx).symm

@[blueprint "lem:take-suffix-eq-of-agree"
  (statement := /-- If the theorems $x,y\in\mathcal J^m$ agree at the positions
    $i,i+1,\dots,i+c-1$ (those below $m$), then their flat states at position $i$ have the
    same window of $c$ goals. -/)]
theorem take_suffix_eq_of_agree {m c : ℕ} {x y : Fin m → J} (i : Fin m)
    (h : ∀ k : ℕ, k < c → ∀ hk : (i : ℕ) + k < m, y ⟨i + k, hk⟩ = x ⟨i + k, hk⟩) :
    (suffix y i).take c = (suffix x i).take c := by
  apply List.ext_getElem?
  intro k
  simp only [suffix, List.getElem?_take, List.getElem?_drop, List.getElem?_ofFn]
  by_cases hk : k < c
  · by_cases hik : (i : ℕ) + k < m
    · rw [ite_eq_left hk, ite_eq_left hk, dite_eq_left hik, dite_eq_left hik, h k hk hik]
    · rw [ite_eq_left hk, ite_eq_left hk, dite_eq_right hik, dite_eq_right hik]
  · rw [ite_eq_right hk, ite_eq_right hk]

/-! ### The probability that a window recurs -/

@[blueprint "lem:frac-take-eq-le"
  (statement := /-- Let $c\le m$ and let $w$ be a list of block types. For a uniform theorem
    $x\in\mathcal J^m$, $n=|\mathcal J|\ge 1$, the first $c$ blocks of $x$ form the list $w$
    with probability at most $n^{-c}$. -/)]
theorem frac_take_ofFn_eq_le [Fintype J] [Nonempty J] {m c : ℕ} (hc : c ≤ m) (w : List J) :
    frac (fun x : Fin m → J => (List.ofFn x).take c = w)
      ≤ (1 / (Fintype.card J : ℝ)) ^ c := by
  classical
  by_cases h : ∃ x₀ : Fin m → J, (List.ofFn x₀).take c = w
  · /-- If some theorem $x^0$ has the prefix $w$, every such theorem agrees with $x^0$ on the
    $c$ coordinates below $c$, which has probability $n^{-c}$. -/
    obtain ⟨x₀, hx₀⟩ := h
    have hS : (Finset.univ.map (Fin.castLEEmb hc)).card = c := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsub : ∀ x : Fin m → J, (List.ofFn x).take c = w →
        ∀ i ∈ Finset.univ.map (Fin.castLEEmb hc), x i = x₀ i := by
      intro x hx i hi
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hi
      exact eq_of_take_ofFn_eq (hx.trans hx₀.symm) _ k.isLt
    calc frac (fun x : Fin m → J => (List.ofFn x).take c = w)
        ≤ frac (fun x : Fin m → J =>
            ∀ i ∈ Finset.univ.map (Fin.castLEEmb hc), x i = x₀ i) := frac_mono hsub
      _ = (1 / (Fintype.card J : ℝ)) ^ (Finset.univ.map (Fin.castLEEmb hc)).card :=
          frac_agree_on _ x₀
      _ = (1 / (Fintype.card J : ℝ)) ^ c := by rw [hS]
  · /-- Otherwise the event is empty. -/
    have h0 : frac (fun x : Fin m → J => (List.ofFn x).take c = w)
        ≤ frac (fun _ : Fin m → J => False) := frac_mono fun x hx => h ⟨x, hx⟩
    rw [frac_false] at h0
    exact h0.trans (by positivity)

@[blueprint "lem:frac-window-seen-le"
  (statement := /-- Let $c\le m$ and fix the training theorems $x^{(1)},\dots,x^{(N)}$. For a
    uniform test theorem $x\in\mathcal J^m$, the window $W_c$ of its initial state occurs
    among the windows of the training states with probability at most $N(m-c+1)\,n^{-c}$.
    Indeed the window of the initial state has $c$ goals, a training state has a window of
    $c$ goals only at the $m-c+1$ positions $j\le m-c$, and each of these $N(m-c+1)$ windows
    is the prefix of $x$ with probability at most $n^{-c}$. -/)]
theorem frac_window_seen_le [Fintype J] [Nonempty J] {m N c : ℕ} (hc : c ≤ m)
    (xs : Fin N → Fin m → J) :
    frac (fun x : Fin m → J => ∃ n j, window c (suffix (xs n) j) = window c (List.ofFn x))
      ≤ ((N * (m - c + 1) : ℕ) : ℝ) * (1 / (Fintype.card J : ℝ)) ^ c := by
  /-- Step 1. A training window that equals the window of the initial state has length $c$,
  hence starts at a position $j\le m-c$. -/
  have hsub : ∀ x : Fin m → J,
      (∃ n j, window c (suffix (xs n) j) = window c (List.ofFn x)) →
      ∃ q : Fin N × Fin (m - c + 1),
        (List.ofFn x).take c = ((List.ofFn (xs q.1)).drop q.2).take c := by
    rintro x ⟨n, j, hnj⟩
    have hnj' : ((List.ofFn (xs n)).drop j).take c = (List.ofFn x).take c := hnj
    have hlen := congrArg List.length hnj'
    simp only [List.length_take, List.length_drop, List.length_ofFn] at hlen
    have hj : (j : ℕ) < m - c + 1 := by
      have := j.isLt
      omega
    exact ⟨(n, ⟨j, hj⟩), hnj'.symm⟩
  /-- Step 2. Union bound over the $N(m-c+1)$ candidate windows. -/
  calc frac (fun x : Fin m → J => ∃ n j, window c (suffix (xs n) j) = window c (List.ofFn x))
      ≤ frac (fun x : Fin m → J => ∃ q : Fin N × Fin (m - c + 1),
          (List.ofFn x).take c = ((List.ofFn (xs q.1)).drop q.2).take c) := frac_mono hsub
    _ ≤ ∑ q : Fin N × Fin (m - c + 1), frac (fun x : Fin m → J =>
          (List.ofFn x).take c = ((List.ofFn (xs q.1)).drop q.2).take c) :=
        frac_exists_le fun (q : Fin N × Fin (m - c + 1)) (x : Fin m → J) =>
          (List.ofFn x).take c = ((List.ofFn (xs q.1)).drop q.2).take c
    _ ≤ ∑ _q : Fin N × Fin (m - c + 1), (1 / (Fintype.card J : ℝ)) ^ c :=
        Finset.sum_le_sum fun q _ => frac_take_ofFn_eq_le hc _
    _ = ((N * (m - c + 1) : ℕ) : ℝ) * (1 / (Fintype.card J : ℝ)) ^ c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]

@[blueprint "lem:frac-pos-window-seen-le"
  (statement := /-- Let $c\le m$ and fix the training theorems. For a uniform test theorem
    $x\in\mathcal J^m$, the position-wise window $W^{\mathrm{pos}}_c$ of its initial state
    occurs among those of the training states with probability at most $N\,n^{-c}$. Indeed
    only the initial states of the $N$ training theorems have $m$ goals, and each of their
    windows is the prefix of $x$ with probability at most $n^{-c}$. -/)]
theorem frac_posWindow_seen_le [Fintype J] [Nonempty J] {m N c : ℕ} (hc : c ≤ m)
    (xs : Fin N → Fin m → J) :
    frac (fun x : Fin m → J =>
        ∃ n j, posWindow c (suffix (xs n) j) = posWindow c (List.ofFn x))
      ≤ (N : ℝ) * (1 / (Fintype.card J : ℝ)) ^ c := by
  /-- Step 1. Equality of the numbers of goals forces the position $j=0$. -/
  have hsub : ∀ x : Fin m → J,
      (∃ n j, posWindow c (suffix (xs n) j) = posWindow c (List.ofFn x)) →
      ∃ n : Fin N, (List.ofFn x).take c = (List.ofFn (xs n)).take c := by
    rintro x ⟨n, j, hnj⟩
    have h1 : ((List.ofFn (xs n)).drop j).length = (List.ofFn x).length :=
      congrArg Prod.fst hnj
    have h2 : ((List.ofFn (xs n)).drop j).take c = (List.ofFn x).take c :=
      congrArg Prod.snd hnj
    simp only [List.length_drop, List.length_ofFn] at h1
    have hj : (j : ℕ) = 0 := by
      have := j.isLt
      omega
    rw [hj, List.drop_zero] at h2
    exact ⟨n, h2.symm⟩
  /-- Step 2. Union bound over the $N$ training theorems. -/
  calc frac (fun x : Fin m → J =>
        ∃ n j, posWindow c (suffix (xs n) j) = posWindow c (List.ofFn x))
      ≤ frac (fun x : Fin m → J =>
          ∃ n : Fin N, (List.ofFn x).take c = (List.ofFn (xs n)).take c) := frac_mono hsub
    _ ≤ ∑ n : Fin N, frac (fun x : Fin m → J =>
          (List.ofFn x).take c = (List.ofFn (xs n)).take c) :=
        frac_exists_le fun (n : Fin N) (x : Fin m → J) =>
          (List.ofFn x).take c = (List.ofFn (xs n)).take c
    _ ≤ ∑ _n : Fin N, (1 / (Fintype.card J : ℝ)) ^ c :=
        Finset.sum_le_sum fun n _ => frac_take_ofFn_eq_le hc _
    _ = (N : ℝ) * (1 / (Fintype.card J : ℝ)) ^ c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Equivariant learners on a representation -/

section Lower

variable {R : Type*}

@[blueprint "lem:mem-rep-data"
  (statement := /-- A pair belongs to the training data of a learner on the representation
    $\varphi$ if and only if it is the pair
    $\bigl(\varphi(x^{(n)}_j,\dots,x^{(n)}_{m-1}),\theta(x^{(n)}_j)\bigr)$ of some position
    $j$ of some training theorem $x^{(n)}$. -/)]
theorem mem_repData [DecidableEq R] [DecidableEq A] {m N : ℕ} {φ : List J → R} {θ : J → A}
    {xs : Fin N → Fin m → J} {p : R × A} :
    p ∈ repData φ θ xs ↔ ∃ n j, (φ (suffix (xs n) j), θ (xs n j)) = p := by
  unfold repData
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, -, hq⟩
    exact ⟨q.1, q.2, hq⟩
  · rintro ⟨n, j, hq⟩
    exact ⟨(n, j), Finset.mem_univ _, hq⟩

@[blueprint "lem:rep-equivariant-blind"
  (statement := /-- \emph{An equivariant learner on a representation is blind at unseen
    values.} Let $m\ge 1$, let $L$ be a permutation-equivariant learner on the values of a
    representation $\varphi$, with lists of at most $B$ actions, and fix the rule table and
    the training theorems. There is a list $D_0$ of at most $B$ actions, not depending on
    the test theorem, such that the prover of $L$ proves a test theorem $x$ only if the
    representation $\varphi(x)$ of its initial state occurred in training or
    $\theta(x_0)\in D_0$. Indeed at two values that do not occur in the data an equivariant
    learner returns the same list. -/)]
theorem rep_equivariant_blind [DecidableEq R] [DecidableEq A] {m N B : ℕ} (hm : 0 < m)
    (φ : List J → R) {L : Finset (R × A) → R → Finset A} (hL : IsEquivariant L)
    (hB : ∀ D z, (L D z).card ≤ B) (θ : J → A) (xs : Fin N → Fin m → J) :
    ∃ D₀ : Finset A, D₀.card ≤ B ∧ ∀ x : Fin m → J, RepLearnerSucc φ L θ xs x →
      (∃ n j, φ (suffix (xs n) j) = φ (List.ofFn x)) ∨ θ (x ⟨0, hm⟩) ∈ D₀ := by
  by_cases h : ∃ r : R, ∀ p ∈ repData φ θ xs, p.1 ≠ r
  · /-- Case 1: some value $r_0$ of the representation does not occur in the data. Take
    $D_0:=L(D,r_0)$. If $\varphi(x)$ does not occur in the data either, then
    $L(D,\varphi(x))=L(D,r_0)$ by equivariance, and success at position $0$ means
    $\theta(x_0)\in L(D,\varphi(x))$. -/
    obtain ⟨r₀, hr₀⟩ := h
    refine ⟨L (repData φ θ xs) r₀, hB _ _, fun x hx => ?_⟩
    by_cases hseen : ∃ n j, φ (suffix (xs n) j) = φ (List.ofFn x)
    · exact Or.inl hseen
    · right
      have hne : ∀ p ∈ repData φ θ xs, p.1 ≠ φ (List.ofFn x) := by
        intro p hp hpe
        obtain ⟨n, j, rfl⟩ := mem_repData.mp hp
        exact hseen ⟨n, j, hpe⟩
      have heq := equivariant_blind hL (repData φ θ xs) hne hr₀
      have h0 : θ (x ⟨0, hm⟩) ∈ L (repData φ θ xs) (φ (List.ofFn x)) := hx ⟨0, hm⟩
      rw [heq] at h0
      exact h0
  · /-- Case 2: every value of the representation occurs in the data; in particular
    $\varphi(x)$ does. -/
    refine ⟨∅, by simp, fun x _ => Or.inl ?_⟩
    by_contra hseen
    apply h
    refine ⟨φ (List.ofFn x), ?_⟩
    intro p hp hpe
    obtain ⟨n, j, rfl⟩ := mem_repData.mp hp
    exact hseen ⟨n, j, hpe⟩

@[blueprint "prop:rep-lower"
  (statement := /-- \emph{Lower bound for equivariant learners on a representation.} Let
    $m\ge 1$, let $\theta$ be a balanced rule table, and let the $N$ training theorems and
    the test theorem be independent and uniform on $\mathcal J^m$. For every representation
    $\varphi$ of the flat states and every permutation-equivariant learner $L$ on the values
    of $\varphi$ whose lists have at most $B$ actions,
    \[
      \mathbb P(\text{the prover of }L\text{ proves the test theorem})
        \le\mathbb P\bigl(\varphi(x)\in\{\varphi(s):s\text{ a training state}\}\bigr)
          +\frac BK,\qquad K=|\mathcal A| .
    \]
    For $\varphi=\mathrm{id}$ the first term is at most $N/n^m$. -/)]
theorem rep_equivariant_lower_bound [Fintype J] [Fintype A] [DecidableEq R] [DecidableEq A]
    {m N B : ℕ} (hm : 0 < m) {θ : J → A} (hθ : IsBalanced θ) (φ : List J → R)
    {L : Finset (R × A) → R → Finset A} (hL : IsEquivariant L)
    (hB : ∀ D z, (L D z).card ≤ B) :
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => RepLearnerSucc φ L θ p.1 p.2)
      ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
          ∃ n j, φ (suffix (p.1 n) j) = φ (List.ofFn p.2))
        + (B : ℝ) / Fintype.card A := by
  have hc : (0 : ℝ) ≤ (B : ℝ) / Fintype.card A := by positivity
  /-- Step 1. For every training sample choose the list $D_0$ of the blindness lemma. -/
  choose d hdB hd using fun xs : Fin N → Fin m → J => rep_equivariant_blind hm φ hL hB θ xs
  /-- Step 2. The list contains $\theta(x_0)$ with probability at most $B/K$: for fixed
  training theorems it is fixed, the first block $x_0$ of the uniform test theorem is
  uniform on $\mathcal J$, and $\theta$ is balanced. -/
  have h2 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => θ (p.2 ⟨0, hm⟩) ∈ d p.1)
      ≤ (B : ℝ) / Fintype.card A := by
    refine frac_le_of_forall_fst hc fun xs => ?_
    refine (frac_coord_le (⟨0, hm⟩ : Fin m) (fun j : J => θ j ∈ d xs)).trans ?_
    refine (hθ.frac_mem_le (d xs)).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdB xs) (Nat.cast_nonneg _)
  /-- Step 3. Success requires one of the two events; union bound. -/
  have h3 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => RepLearnerSucc φ L θ p.1 p.2)
      ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
        (∃ n j, φ (suffix (p.1 n) j) = φ (List.ofFn p.2)) ∨ θ (p.2 ⟨0, hm⟩) ∈ d p.1) :=
    frac_mono fun p hp => hd p.1 p.2 hp
  have h4 := frac_or_le
    (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
      ∃ n j, φ (suffix (p.1 n) j) = φ (List.ofFn p.2))
    (fun p : (Fin N → Fin m → J) × (Fin m → J) => θ (p.2 ⟨0, hm⟩) ∈ d p.1)
  exact h3.trans (h4.trans (add_le_add le_rfl h2))

end Lower

@[blueprint "thm:window-lower"
  (statement := /-- \emph{Lower bound on windows.} Let $1\le c\le m$, let $\theta$ be a
    balanced rule table, and let the training theorems and the test theorem be independent
    and uniform on $\mathcal J^m$. For every permutation-equivariant learner $L$ on the
    windows $W_c$ of the first $c$ goals, with lists of at most $B$ actions,
    \[
      \mathbb P(\text{the prover of }L\text{ proves the test theorem})
        \le\frac{N(m-c+1)}{n^c}+\frac BK .
    \]
    For $c=m$ this is the lower bound for equivariant flat learners. -/)]
theorem window_lower_bound [Fintype J] [Nonempty J] [DecidableEq J] [Fintype A]
    [DecidableEq A] {m N B c : ℕ} (hm : 0 < m) (hcm : c ≤ m) {θ : J → A} (hθ : IsBalanced θ)
    {L : Finset (List J × A) → List J → Finset A} (hL : IsEquivariant L)
    (hB : ∀ D z, (L D z).card ≤ B) :
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => RepLearnerSucc (window c) L θ p.1 p.2)
      ≤ ((N * (m - c + 1) : ℕ) : ℝ) / (Fintype.card J : ℝ) ^ c
        + (B : ℝ) / Fintype.card A := by
  have h1 := rep_equivariant_lower_bound (N := N) hm hθ (window c) hL hB
  have h2 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
      ∃ n j, window c (suffix (p.1 n) j) = window c (List.ofFn p.2))
      ≤ ((N * (m - c + 1) : ℕ) : ℝ) / (Fintype.card J : ℝ) ^ c := by
    refine frac_le_of_forall_fst (by positivity) fun xs => ?_
    refine (frac_window_seen_le hcm xs).trans (le_of_eq ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
  linarith

@[blueprint "thm:pos-window-lower"
  (statement := /-- \emph{Lower bound on position-wise windows.} Let $1\le c\le m$, let
    $\theta$ be a balanced rule table, and let the training theorems and the test theorem be
    independent and uniform on $\mathcal J^m$. For every permutation-equivariant learner $L$
    on the position-wise windows $W^{\mathrm{pos}}_c$, with lists of at most $B$ actions,
    \[
      \mathbb P(\text{the prover of }L\text{ proves the test theorem})
        \le\frac{N}{n^c}+\frac BK .
    \] -/)]
theorem posWindow_lower_bound [Fintype J] [Nonempty J] [DecidableEq J] [Fintype A]
    [DecidableEq A] {m N B c : ℕ} (hm : 0 < m) (hcm : c ≤ m) {θ : J → A} (hθ : IsBalanced θ)
    {L : Finset ((ℕ × List J) × A) → ℕ × List J → Finset A} (hL : IsEquivariant L)
    (hB : ∀ D z, (L D z).card ≤ B) :
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
        RepLearnerSucc (posWindow c) L θ p.1 p.2)
      ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ c + (B : ℝ) / Fintype.card A := by
  have h1 := rep_equivariant_lower_bound (N := N) hm hθ (posWindow c) hL hB
  have h2 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
      ∃ n j, posWindow c (suffix (p.1 n) j) = posWindow c (List.ofFn p.2))
      ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ c := by
    refine frac_le_of_forall_fst (by positivity) fun xs => ?_
    refine (frac_posWindow_seen_le hcm xs).trans (le_of_eq ?_)
    rw [one_div, inv_pow, div_eq_mul_inv]
  linarith

/-! ### The memorizing learner -/

section Memorize

variable {R : Type*}

@[blueprint "lem:mem-recorded"
  (statement := /-- An action $a$ is recorded at the value $r$ in the data $D$ if and only if
    $(r,a)\in D$. -/)]
theorem mem_recorded [DecidableEq R] [DecidableEq A] {D : Finset (R × A)} {r : R} {a : A} :
    a ∈ recorded D r ↔ (r, a) ∈ D := by
  unfold recorded
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hpD, hpr⟩ := Finset.mem_filter.mp hp
    have e : (r, p.2) = p := Prod.ext hpr.symm rfl
    rw [e]
    exact hpD
  · intro h
    exact ⟨(r, a), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

@[blueprint "lem:mem-learner-card"
  (statement := /-- The lists of the memorizing learner have at most one action. -/)]
theorem memLearner_card_le_one [DecidableEq R] [DecidableEq A] (D : Finset (R × A)) (r : R) :
    (memLearner D r).card ≤ 1 := by
  unfold memLearner
  split_ifs with h
  · exact h
  · simp

@[blueprint "lem:recorded-map"
  (statement := /-- Renaming the values of the representation by a permutation $\sigma$
    does not change the recorded actions:
    $\mathrm{rec}(\sigma D,\sigma r)=\mathrm{rec}(D,r)$. -/)]
theorem recorded_map [DecidableEq R] [DecidableEq A] (σ : Equiv.Perm R) (D : Finset (R × A))
    (z : R) :
    recorded (D.map (Equiv.prodCongr σ (Equiv.refl A)).toEmbedding) (σ z) = recorded D z := by
  ext a
  rw [mem_recorded, mem_recorded, Finset.mem_map]
  constructor
  · rintro ⟨q, hq, hqe⟩
    have h1 : σ q.1 = σ z := congrArg Prod.fst hqe
    have h2 : q.2 = a := congrArg Prod.snd hqe
    have e : (z, a) = q := Prod.ext (σ.injective h1).symm h2.symm
    rw [e]
    exact hq
  · intro h
    exact ⟨(z, a), h, rfl⟩

@[blueprint "lem:mem-learner-equivariant"
  (statement := /-- The memorizing learner is permutation-equivariant: it treats the values
    of the representation as opaque tokens. -/)]
theorem memLearner_isEquivariant [DecidableEq R] [DecidableEq A] :
    IsEquivariant (memLearner : Finset (R × A) → R → Finset A) := by
  intro σ D z
  unfold memLearner
  rw [recorded_map]

@[blueprint "lem:rep-seen-mem-succ"
  (statement := /-- \emph{The memorizing learner succeeds on seen states.} Let $\varphi$ be
    a representation that determines the first goal of the state: $\varphi(s)=\varphi(s')$
    implies that $s$ and $s'$ have the same first goal. If, under $\varphi$, every state of
    the proof of the test theorem $x$ occurred in training, then the prover of the
    memorizing learner on $\varphi$ proves $x$, for every rule table. Indeed all the actions
    recorded at $\varphi(x_i,\dots,x_{m-1})$ are $\theta(x_i)$. -/)]
theorem RepSeen.memLearner_succ [DecidableEq R] [DecidableEq A] {m N : ℕ} {φ : List J → R}
    (hφ : ∀ s s' : List J, φ s = φ s' → s.head? = s'.head?) (θ : J → A)
    {xs : Fin N → Fin m → J} {x : Fin m → J} (h : RepSeen φ xs x) :
    RepLearnerSucc φ memLearner θ xs x := by
  intro i
  obtain ⟨n, j, hnj⟩ := h i
  /-- Step 1. A training state with the same representation as the state at position $i$
  has the first goal $x_i$. -/
  have hhead : ∀ n' j', φ (suffix (xs n') j') = φ (suffix x i) → xs n' j' = x i := by
    intro n' j' he
    have h1 := hφ _ _ he
    rw [head?_suffix, head?_suffix] at h1
    exact Option.some.inj h1
  /-- Step 2. Hence the set of the actions recorded at this representation is
  $\{\theta(x_i)\}$. -/
  have hrec : recorded (repData φ θ xs) (φ (suffix x i)) = {θ (x i)} := by
    ext a
    rw [mem_recorded, mem_repData, Finset.mem_singleton]
    constructor
    · rintro ⟨n', j', he⟩
      have h1 : φ (suffix (xs n') j') = φ (suffix x i) := congrArg Prod.fst he
      have h2 : θ (xs n' j') = a := congrArg Prod.snd he
      rw [← h2, hhead n' j' h1]
    · rintro rfl
      exact ⟨n, j, Prod.ext hnj (congrArg θ (hhead n j hnj))⟩
  /-- Step 3. It has one element, so the memorizing learner returns it. -/
  change θ (x i) ∈ memLearner (repData φ θ xs) (φ (suffix x i))
  unfold memLearner
  rw [hrec, Finset.card_singleton, ite_eq_left le_rfl]
  exact Finset.mem_singleton_self _

end Memorize

@[blueprint "lem:window-head"
  (statement := /-- For $c\ge 1$ the window $W_c$ determines the first goal of the state. -/)]
theorem window_head {c : ℕ} (hc : 0 < c) (s s' : List J) (h : window c s = window c s') :
    s.head? = s'.head? := by
  have h' : (s.take c).head? = (s'.take c).head? := congrArg List.head? h
  rw [List.head?_take, List.head?_take, ite_eq_right hc.ne', ite_eq_right hc.ne'] at h'
  exact h'

@[blueprint "lem:pos-window-head"
  (statement := /-- For $c\ge 1$ the position-wise window $W^{\mathrm{pos}}_c$ determines the
    first goal of the state. -/)]
theorem posWindow_head {c : ℕ} (hc : 0 < c) (s s' : List J)
    (h : posWindow c s = posWindow c s') : s.head? = s'.head? :=
  window_head hc s s' (congrArg Prod.snd h)

@[blueprint "lem:rep-seen-window-of-pos"
  (statement := /-- If every state of the proof of $x$ occurred in training under the
    position-wise window $W^{\mathrm{pos}}_c$, it also did under the window $W_c$. -/)]
theorem RepSeen.window_of_posWindow {c m N : ℕ} {xs : Fin N → Fin m → J} {x : Fin m → J}
    (h : RepSeen (posWindow c) xs x) : RepSeen (window c) xs x := by
  intro i
  obtain ⟨n, j, hnj⟩ := h i
  exact ⟨n, j, congrArg Prod.snd hnj⟩

/-! ### Upper bound: windows are covered after `n ^ c log m` theorems -/

@[blueprint "lem:frac-take-suffix-ne-le"
  (statement := /-- Fix a theorem $x\in\mathcal J^m$, a position $i$ and $c$. For a uniform
    theorem $y\in\mathcal J^m$, $n=|\mathcal J|\ge 1$, the window $W_c$ of the state of $y$
    at position $i$ differs from that of $x$ with probability at most $1-n^{-c}$. Indeed the
    two windows coincide when $y$ agrees with $x$ on the at most $c$ coordinates
    $i,\dots,i+c-1$. -/)]
theorem frac_take_suffix_ne_le [Fintype J] [Nonempty J] {m : ℕ} (c : ℕ) (x : Fin m → J)
    (i : Fin m) :
    frac (fun y : Fin m → J => (suffix y i).take c ≠ (suffix x i).take c)
      ≤ 1 - (1 / (Fintype.card J : ℝ)) ^ c := by
  classical
  /-- Step 1. A set $S$ of at most $c$ coordinates on which agreement with $x$ implies the
  same window. -/
  obtain ⟨S, hS, hagree⟩ : ∃ S : Finset (Fin m), S.card ≤ c ∧
      ∀ y : Fin m → J, (∀ t ∈ S, y t = x t) → (suffix y i).take c = (suffix x i).take c := by
    refine ⟨Finset.univ.image fun k : Fin c =>
      if h : (i : ℕ) + k < m then (⟨i + k, h⟩ : Fin m) else i, ?_, ?_⟩
    · exact Finset.card_image_le.trans (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin]))
    · intro y hy
      refine take_suffix_eq_of_agree i fun k hk hik => ?_
      apply hy
      exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, dite_eq_left hik⟩
  have hn1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hq0 : (0 : ℝ) ≤ 1 / (Fintype.card J : ℝ) := by positivity
  have hq1 : 1 / (Fintype.card J : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hn1
  /-- Step 2. Agreement on $S$ has probability $n^{-|S|}\ge n^{-c}$; pass to the
  complement. -/
  have h1 : frac (fun y : Fin m → J => (suffix y i).take c ≠ (suffix x i).take c)
      ≤ frac (fun y : Fin m → J => ¬ ∀ t ∈ S, y t = x t) :=
    frac_mono fun y hy hall => hy (hagree y hall)
  have h2 : frac (fun y : Fin m → J => ¬ ∀ t ∈ S, y t = x t)
      = 1 - (1 / (Fintype.card J : ℝ)) ^ S.card := by
    rw [frac_not, frac_agree_on]
  have h3 : (1 / (Fintype.card J : ℝ)) ^ c ≤ (1 / (Fintype.card J : ℝ)) ^ S.card :=
    pow_le_pow_of_le_one hq0 hq1 hS
  linarith

@[blueprint "lem:frac-forall-take-suffix-ne-le"
  (statement := /-- Fix a test theorem $x$, a position $i$ and $c$. For $N$ independent
    uniform training theorems, the probability that none of them has, at the same position
    $i$, the window $W_c$ of $x$ is at most $(1-n^{-c})^N$. -/)]
theorem frac_forall_take_suffix_ne_le [Fintype J] [Nonempty J] {m : ℕ} (N c : ℕ)
    (x : Fin m → J) (i : Fin m) :
    frac (fun xs : Fin N → Fin m → J =>
        ∀ n, (suffix (xs n) i).take c ≠ (suffix x i).take c)
      ≤ (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N := by
  have h1 := frac_forall_pi (ι := Fin N)
    (fun y : Fin m → J => (suffix y i).take c ≠ (suffix x i).take c)
  rw [Fintype.card_fin] at h1
  rw [h1]
  exact pow_le_pow_left₀ (frac_nonneg _) (frac_take_suffix_ne_le c x i) N

@[blueprint "thm:window-upper"
  (statement := /-- \emph{Upper bound on windows.} Let the $N$ training theorems and the
    test theorem be independent and uniform on $\mathcal J^m$, $n=|\mathcal J|\ge 1$. Then
    \[
      \mathbb P\bigl(\text{some state of the test theorem has a position-wise window }
        W^{\mathrm{pos}}_c\text{ that did not occur in training}\bigr)
        \le m\Bigl(1-\frac1{n^c}\Bigr)^{N}\le m\,e^{-N/n^c} .
    \]
    Indeed, for each of the $m$ positions, each training theorem has the window of the test
    theorem at the same position with probability at least $n^{-c}$, independently. -/)]
theorem posWindow_upper_bound [Fintype J] [Nonempty J] (m N c : ℕ) :
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => ¬ RepSeen (posWindow c) p.1 p.2)
      ≤ (m : ℝ) * (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N ∧
    (m : ℝ) * (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N
      ≤ (m : ℝ) * Real.exp (-((N : ℝ) / (Fintype.card J : ℝ) ^ c)) := by
  have hn1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hq0 : (0 : ℝ) ≤ 1 / (Fintype.card J : ℝ) := by positivity
  have hq1 : 1 / (Fintype.card J : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hn1
  have hqc1 : (1 / (Fintype.card J : ℝ)) ^ c ≤ 1 := pow_le_one₀ hq0 hq1
  have hbase : (0 : ℝ) ≤ 1 - (1 / (Fintype.card J : ℝ)) ^ c := by linarith
  constructor
  · /-- Step 1. Failure means that at some position $i$ no training theorem has, at the same
    position $i$, the window of the test theorem (two states at the same position have the
    same number of goals). -/
    have hsub : ∀ p : (Fin N → Fin m → J) × (Fin m → J), ¬ RepSeen (posWindow c) p.1 p.2 →
        ∃ i : Fin m, ∀ n, (suffix (p.1 n) i).take c ≠ (suffix p.2 i).take c := by
      intro p hp
      have hp' : ∃ i : Fin m, ∀ n j,
          posWindow c (suffix (p.1 n) j) ≠ posWindow c (suffix p.2 i) := by
        simpa [RepSeen] using hp
      obtain ⟨i, hi⟩ := hp'
      exact ⟨i, fun n hn =>
        hi n i (Prod.ext ((suffix_length _ _).trans (suffix_length _ _).symm) hn)⟩
    /-- Step 2. For a fixed position and a fixed test theorem this has probability at most
    $(1-n^{-c})^N$. -/
    have hfix : ∀ i : Fin m, frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
        ∀ n, (suffix (p.1 n) i).take c ≠ (suffix p.2 i).take c)
        ≤ (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N := by
      intro i
      refine frac_le_of_forall_snd (pow_nonneg hbase _) fun x => ?_
      exact frac_forall_take_suffix_ne_le N c x i
    /-- Step 3. Union bound over the $m$ positions. -/
    calc frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => ¬ RepSeen (posWindow c) p.1 p.2)
        ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
            ∃ i : Fin m, ∀ n, (suffix (p.1 n) i).take c ≠ (suffix p.2 i).take c) :=
          frac_mono hsub
      _ ≤ ∑ i : Fin m, frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
            ∀ n, (suffix (p.1 n) i).take c ≠ (suffix p.2 i).take c) :=
          frac_exists_le fun (i : Fin m) (p : (Fin N → Fin m → J) × (Fin m → J)) =>
            ∀ n, (suffix (p.1 n) i).take c ≠ (suffix p.2 i).take c
      _ ≤ ∑ _i : Fin m, (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N :=
          Finset.sum_le_sum fun i _ => hfix i
      _ = (m : ℝ) * (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · /-- Step 4. Since $0\le 1-n^{-c}\le e^{-n^{-c}}$, raising to the power $N$ gives
    $(1-n^{-c})^N\le e^{-N/n^c}$. -/
    have h1 : 1 - (1 / (Fintype.card J : ℝ)) ^ c
        ≤ Real.exp (-((1 / (Fintype.card J : ℝ)) ^ c)) := by
      have := Real.add_one_le_exp (-((1 / (Fintype.card J : ℝ)) ^ c))
      linarith
    have h2 : (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N
        ≤ Real.exp (-((N : ℝ) / (Fintype.card J : ℝ) ^ c)) :=
      calc (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N
          ≤ Real.exp (-((1 / (Fintype.card J : ℝ)) ^ c)) ^ N := pow_le_pow_left₀ hbase h1 _
        _ = Real.exp ((N : ℝ) * (-((1 / (Fintype.card J : ℝ)) ^ c))) :=
          (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((N : ℝ) / (Fintype.card J : ℝ) ^ c)) := by
          congr 1
          rw [one_div, inv_pow]
          ring
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)

@[blueprint "thm:window-mem-failure"
  (statement := /-- \emph{The memorizing learner on windows.} Let $c\ge 1$, let the training
    theorems and the test theorem be independent and uniform on $\mathcal J^m$, and let
    $\theta$ be any rule table. The prover of the memorizing learner on the position-wise
    windows $W^{\mathrm{pos}}_c$, and the prover of the memorizing learner on the windows
    $W_c$, each fail with probability at most $m(1-n^{-c})^N$. -/)]
theorem window_mem_failure_le [Fintype J] [Nonempty J] [DecidableEq J] [DecidableEq A]
    {c : ℕ} (hc : 0 < c) (m N : ℕ) (θ : J → A) :
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
        ¬ RepLearnerSucc (posWindow c) memLearner θ p.1 p.2)
      ≤ (m : ℝ) * (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N ∧
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
        ¬ RepLearnerSucc (window c) memLearner θ p.1 p.2)
      ≤ (m : ℝ) * (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N := by
  have hub := (posWindow_upper_bound (J := J) m N c).1
  /-- The memorizing learner on $W^{\mathrm{pos}}_c$ fails only if some position-wise window
  of the test theorem did not occur in training. -/
  have h1 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
      ¬ RepLearnerSucc (posWindow c) memLearner θ p.1 p.2)
      ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => ¬ RepSeen (posWindow c) p.1 p.2) :=
    frac_mono fun p hp hseen => hp (hseen.memLearner_succ (posWindow_head hc) θ)
  /-- The same holds on $W_c$, because a position-wise window that occurred in training is in
  particular a window that occurred in training. -/
  have h2 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
      ¬ RepLearnerSucc (window c) memLearner θ p.1 p.2)
      ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => ¬ RepSeen (posWindow c) p.1 p.2) :=
    frac_mono fun p hp hseen =>
      hp (hseen.window_of_posWindow.memLearner_succ (window_head hc) θ)
  exact ⟨h1.trans hub, h2.trans hub⟩

/-! ### The thresholds -/

@[blueprint "thm:window"
  (statement := /-- \emph{A hierarchy of representations.} In the rule-table family with
    $n=|\mathcal J|$ block types, $m$ blocks per theorem, $K=|\mathcal A|$ actions, a
    balanced rule table and lists of at most $B$ actions, let $1\le c\le m$ and
    $\delta>0$.
    \begin{enumerate}
      \item If the prover of a permutation-equivariant learner on the windows $W_c$ of the
        first $c$ goals succeeds with probability at least $1-\delta$, then
        $N(m-c+1)\ge(1-\delta-B/K)\,n^c$.
      \item If the prover of a permutation-equivariant learner on the position-wise windows
        $W^{\mathrm{pos}}_c$ succeeds with probability at least $1-\delta$, then
        $N\ge(1-\delta-B/K)\,n^c$.
      \item If $N\ge n^c\log\frac m\delta$, the memorizing learner, which is
        permutation-equivariant with lists of one action, succeeds with probability at
        least $1-\delta$ on either representation.
    \end{enumerate}
    For $c=m$ this is the flat learner and for $c=1$ the block-local learner: the number of
    training theorems is a polynomial of degree $c$ in the number of block types, where $c$
    is the number of goals that the representation does not separate. -/)]
theorem window_separation [Fintype J] [Nonempty J] [DecidableEq J] [Fintype A]
    [DecidableEq A] {m N B c : ℕ} (hc : 0 < c) (hcm : c ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {θ : J → A} (hθ : IsBalanced θ) :
    (∀ L : Finset (List J × A) → List J → Finset A, IsEquivariant L →
        (∀ D z, (L D z).card ≤ B) →
        1 - δ ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
          RepLearnerSucc (window c) L θ p.1 p.2) →
        (1 - δ - (B : ℝ) / Fintype.card A) * (Fintype.card J : ℝ) ^ c
          ≤ ((N * (m - c + 1) : ℕ) : ℝ)) ∧
      (∀ L : Finset ((ℕ × List J) × A) → ℕ × List J → Finset A, IsEquivariant L →
        (∀ D z, (L D z).card ≤ B) →
        1 - δ ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
          RepLearnerSucc (posWindow c) L θ p.1 p.2) →
        (1 - δ - (B : ℝ) / Fintype.card A) * (Fintype.card J : ℝ) ^ c ≤ N) ∧
      ((Fintype.card J : ℝ) ^ c * Real.log (m / δ) ≤ N →
        frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
            ¬ RepLearnerSucc (posWindow c) memLearner θ p.1 p.2) ≤ δ ∧
          frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
            ¬ RepLearnerSucc (window c) memLearner θ p.1 p.2) ≤ δ) := by
  have hm : 0 < m := lt_of_lt_of_le hc hcm
  have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hpow : (0 : ℝ) < (Fintype.card J : ℝ) ^ c := pow_pos hn c
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_⟩
  · intro L hL hB hsucc
    /-- Part 1. By the lower bound on windows, $1-\delta\le N(m-c+1)/n^c+B/K$; multiply by
    $n^c>0$. -/
    have hub := window_lower_bound (N := N) hm hcm hθ hL hB
    have h1 : 1 - δ - (B : ℝ) / Fintype.card A
        ≤ ((N * (m - c + 1) : ℕ) : ℝ) / (Fintype.card J : ℝ) ^ c := by linarith
    exact (le_div_iff₀ hpow).mp h1
  · intro L hL hB hsucc
    /-- Part 2. By the lower bound on position-wise windows, $1-\delta\le N/n^c+B/K$. -/
    have hub := posWindow_lower_bound (N := N) hm hcm hθ hL hB
    have h1 : 1 - δ - (B : ℝ) / Fintype.card A ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ c := by
      linarith
    exact (le_div_iff₀ hpow).mp h1
  · intro hN
    /-- Part 3. The failure probability is at most $m(1-n^{-c})^N\le m\,e^{-N/n^c}$, and
    $N\ge n^c\log\frac m\delta$ gives $e^{-N/n^c}\le\delta/m$. -/
    have hmδ : (0 : ℝ) < m / δ := div_pos hm' hδ
    have hlog : Real.log (m / δ) ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ c := by
      rw [le_div_iff₀ hpow, mul_comm (Real.log (m / δ))]
      exact hN
    have hexp : Real.exp (-((N : ℝ) / (Fintype.card J : ℝ) ^ c)) ≤ δ / m :=
      calc Real.exp (-((N : ℝ) / (Fintype.card J : ℝ) ^ c))
          ≤ Real.exp (-Real.log (m / δ)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
        _ = (m / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hmδ]
        _ = δ / m := inv_div _ _
    have hδ' : (m : ℝ) * (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N ≤ δ :=
      calc (m : ℝ) * (1 - (1 / (Fintype.card J : ℝ)) ^ c) ^ N
          ≤ (m : ℝ) * Real.exp (-((N : ℝ) / (Fintype.card J : ℝ) ^ c)) :=
            (posWindow_upper_bound (J := J) m N c).2
        _ ≤ m * (δ / m) := mul_le_mul_of_nonneg_left hexp hm'.le
        _ = δ := by field_simp
    have hfail := window_mem_failure_le (J := J) hc m N θ
    exact ⟨hfail.1.trans hδ', hfail.2.trans hδ'⟩

/-! ### The two ends of the hierarchy -/

@[blueprint "lem:rep-seen-window-one"
  (statement := /-- For $c=1$ the event that every window of the test theorem occurred in
    training is the success event of the block-local exact-match prover: every block type
    of the test theorem occurred in some training theorem. -/)]
theorem repSeen_window_one_iff {m N : ℕ} (xs : Fin N → Fin m → J) (x : Fin m → J) :
    RepSeen (window 1) xs x ↔ HierExactSucc xs x := by
  unfold RepSeen HierExactSucc
  refine forall_congr' fun i => exists_congr fun n => exists_congr fun j => ?_
  change (suffix (xs n) j).take 1 = (suffix x i).take 1 ↔ xs n j = x i
  rw [take_one_suffix, take_one_suffix]
  constructor
  · intro h
    exact (List.cons.inj h).1
  · intro h
    rw [h]

@[blueprint "lem:rep-learner-succ-window-flat"
  (statement := /-- For $c\ge m$ the window $W_c$ of a flat state is the state itself, so the
    prover of a learner on $W_c$ is its flat prover. -/)]
theorem repLearnerSucc_window_of_le [DecidableEq J] [DecidableEq A] {m N c : ℕ} (hmc : m ≤ c)
    (L : Finset (List J × A) → List J → Finset A) (θ : J → A) (xs : Fin N → Fin m → J)
    (x : Fin m → J) :
    RepLearnerSucc (window c) L θ xs x ↔ FlatLearnerSucc L θ xs x := by
  have hw : ∀ (y : Fin m → J) (i : Fin m), window c (suffix y i) = suffix y i := by
    intro y i
    refine List.take_of_length_le ?_
    rw [suffix_length]
    omega
  have hD : repData (window c) θ xs = flatData θ xs := by
    unfold repData flatData
    exact Finset.image_congr fun q _ => Prod.ext (hw _ _) rfl
  unfold RepLearnerSucc FlatLearnerSucc
  rw [hD]
  refine forall_congr' fun i => ?_
  rw [hw]

@[blueprint "lem:rep-learner-succ-reach-in"
  (statement := /-- The success event of the prover of a learner $L$ on a representation
    $\varphi$ is success of exhaustive list search: with $D_\varphi$ the represented
    training data, list search with the lists $K(s)=L(D_\varphi,\varphi(s))$ proves the
    theorem $x$ in the flat system of the rule table $\theta$ within $T\ge m$ steps if and
    only if $\theta(x_i)\in L(D_\varphi,\varphi(x_i,\dots,x_{m-1}))$ for all $i$. -/)]
theorem repLearnerSucc_iff_reachIn {R : Type*} [DecidableEq R] [DecidableEq A] {m N T : ℕ}
    (hT : m ≤ T) (φ : List J → R) (L : Finset (R × A) → R → Finset A) (θ : J → A)
    (xs : Fin N → Fin m → J) (x : Fin m → J) :
    RepLearnerSucc φ L θ xs x ↔
      (tableSystem θ).flat.ReachIn
        (fun s : Option (List J) => (L (repData φ θ xs) (φ (s.getD [])) : Set A)) T
        (some (List.ofFn x)) := by
  rw [tableSystem_reachIn_iff θ _ hT x]
  refine forall_congr' fun i => ?_
  exact Finset.mem_coe.symm

/-! ### Sharing across positions -/

@[blueprint "cor:position-sharing"
  (statement := /-- \emph{Sharing across positions is worth a factor $m$.} In the rule-table
    family with a balanced rule table, $m\ge 1$ and $\delta>0$:
    \begin{enumerate}
      \item if the prover of a permutation-equivariant learner on the pairs (position,
        active block), i.e.\ on $W^{\mathrm{pos}}_1$, with lists of at most $B$ actions
        succeeds with probability at least $1-\delta$, then $N\ge(1-\delta-B/K)\,n$;
      \item if $N\ge\frac nm\log\frac m\delta$, the memorizing learner on the active block
        alone, i.e.\ on $W_1$, succeeds with probability at least $1-\delta$.
    \end{enumerate}
    Both learners read the active block; the one that shares what it learns between the $m$
    positions needs fewer training theorems by a factor $m$, up to a logarithm. -/)]
theorem position_sharing_separation [Fintype J] [Nonempty J] [DecidableEq J] [Fintype A]
    [DecidableEq A] {m N B : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) {θ : J → A}
    (hθ : IsBalanced θ) :
    (∀ L : Finset ((ℕ × List J) × A) → ℕ × List J → Finset A, IsEquivariant L →
        (∀ D z, (L D z).card ≤ B) →
        1 - δ ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
          RepLearnerSucc (posWindow 1) L θ p.1 p.2) →
        (1 - δ - (B : ℝ) / Fintype.card A) * (Fintype.card J : ℝ) ≤ N) ∧
      ((Fintype.card J : ℝ) / m * Real.log (m / δ) ≤ N →
        frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
          ¬ RepLearnerSucc (window 1) memLearner θ p.1 p.2) ≤ δ) := by
  constructor
  · intro L hL hB hsucc
    /-- Part 1 is the threshold on position-wise windows with $c=1$. -/
    have h := (window_separation (N := N) (B := B) Nat.one_pos hm hδ hθ).2.1 L hL hB hsucc
    rwa [pow_one] at h
  · intro hN
    /-- Part 2. The memorizing learner on $W_1$ fails only if some block type of the test
    theorem never occurred in training, which has probability at most $\delta$ by the upper
    bound for the block-local exact-match prover. -/
    have h1 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
        ¬ RepLearnerSucc (window 1) memLearner θ p.1 p.2)
        ≤ frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc p.1 p.2) :=
      frac_mono fun p hp hseen => hp
        (((repSeen_window_one_iff p.1 p.2).mpr hseen).memLearner_succ
          (window_head Nat.one_pos) θ)
    exact h1.trans ((context_separation (J := J) (A := A) (N := N) (B := 0) hm hδ).2 hN)

/-! ### The position-wise block learner: exact success probability -/

@[blueprint "lem:mem-learner-succ-iff"
  (statement := /-- Let $\varphi$ be a representation that determines the first goal of the
    state. The prover of the memorizing learner on $\varphi$ proves the test theorem $x$ if
    and only if, under $\varphi$, every state of the proof of $x$ occurred in training: at a
    value that does not occur in the data nothing is recorded and its list is empty. -/)]
theorem repLearnerSucc_memLearner_iff {R : Type*} [DecidableEq R] [DecidableEq A] {m N : ℕ}
    {φ : List J → R} (hφ : ∀ s s' : List J, φ s = φ s' → s.head? = s'.head?) (θ : J → A)
    (xs : Fin N → Fin m → J) (x : Fin m → J) :
    RepLearnerSucc φ memLearner θ xs x ↔ RepSeen φ xs x := by
  constructor
  · intro h i
    have hi : θ (x i) ∈ memLearner (repData φ θ xs) (φ (suffix x i)) := h i
    have hrec : θ (x i) ∈ recorded (repData φ θ xs) (φ (suffix x i)) := by
      unfold memLearner at hi
      split_ifs at hi with hcard
      · exact hi
      · simp at hi
    obtain ⟨n, j, he⟩ := mem_repData.mp (mem_recorded.mp hrec)
    exact ⟨n, j, congrArg Prod.fst he⟩
  · intro h
    exact h.memLearner_succ hφ θ

@[blueprint "lem:pos-window-one-suffix-eq"
  (statement := /-- Two flat states have the same position-wise window of one goal if and
    only if they are at the same position and have the same first goal:
    $W^{\mathrm{pos}}_1(y_j,\dots,y_{m-1})=W^{\mathrm{pos}}_1(x_i,\dots,x_{m-1})$ if and only
    if $j=i$ and $y_j=x_i$. -/)]
theorem posWindow_one_suffix_eq_iff {m : ℕ} (x y : Fin m → J) (i j : Fin m) :
    posWindow 1 (suffix y j) = posWindow 1 (suffix x i) ↔ j = i ∧ y j = x i := by
  constructor
  · intro h
    have h1 : (suffix y j).length = (suffix x i).length := congrArg Prod.fst h
    have h2 : (suffix y j).take 1 = (suffix x i).take 1 := congrArg Prod.snd h
    rw [suffix_length, suffix_length] at h1
    rw [take_one_suffix, take_one_suffix] at h2
    have hji : j = i := by
      apply Fin.ext
      have := j.isLt
      have := i.isLt
      omega
    exact ⟨hji, (List.cons.inj h2).1⟩
  · rintro ⟨hji, h⟩
    rw [hji] at h ⊢
    refine Prod.ext ((suffix_length _ _).trans (suffix_length _ _).symm) ?_
    change (suffix y i).take 1 = (suffix x i).take 1
    rw [take_one_suffix, take_one_suffix, h]

@[blueprint "lem:rep-seen-pos-window-one"
  (statement := /-- Under the position-wise window of one goal, every state of the proof of
    the test theorem $x$ occurred in training if and only if, for every position $i$, the
    block $x_i$ occurs at the same position $i$ of some training theorem. -/)]
theorem repSeen_posWindow_one_iff {m N : ℕ} (xs : Fin N → Fin m → J) (x : Fin m → J) :
    RepSeen (posWindow 1) xs x ↔ ∀ i : Fin m, ∃ n, xs n i = x i := by
  unfold RepSeen
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨n, j, h⟩
    obtain ⟨hji, hy⟩ := (posWindow_one_suffix_eq_iff x (xs n) i j).mp h
    rw [hji] at hy
    exact ⟨n, hy⟩
  · rintro ⟨n, h⟩
    exact ⟨n, i, (posWindow_one_suffix_eq_iff x (xs n) i i).mpr ⟨rfl, h⟩⟩

@[blueprint "lem:frac-exists-coord-eq"
  (statement := /-- For $N$ independent uniform points $y_1,\dots,y_N$ and an independent
    uniform point $y$ of a set $\mathcal J$ with $n\ge 1$ elements, $y$ is one of the $y_k$
    with probability $1-(1-1/n)^N$. -/)]
theorem frac_exists_coord_eq [Fintype J] [Nonempty J] (N : ℕ) :
    frac (fun q : (Fin N → J) × J => ∃ n, q.1 n = q.2)
      = 1 - (1 - 1 / (Fintype.card J : ℝ)) ^ N := by
  have hne : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := J)).ne'
  /-- For a fixed point $y$, none of the $N$ points is $y$ with probability $(1-1/n)^N$. -/
  have hfib : ∀ y : J, frac (fun ys : Fin N → J => ¬ ∃ n, ys n = y)
      = (1 - 1 / (Fintype.card J : ℝ)) ^ N := by
    intro y
    have e : (fun ys : Fin N → J => ¬ ∃ n, ys n = y) = fun ys : Fin N → J => ∀ n, ys n ≠ y :=
      funext fun ys => propext not_exists
    have h := frac_forall_pi (ι := Fin N) (fun a : J => a ≠ y)
    rw [frac_ne, Fintype.card_fin] at h
    rw [e, h]
  /-- Average over $y$ and pass to the complement. -/
  have hnot : frac (fun q : (Fin N → J) × J => ¬ ∃ n, q.1 n = q.2)
      = (1 - 1 / (Fintype.card J : ℝ)) ^ N :=
    calc frac (fun q : (Fin N → J) × J => ¬ ∃ n, q.1 n = q.2)
        = (∑ y : J, frac (fun ys : Fin N → J => ¬ ∃ n, ys n = y)) / Fintype.card J :=
          frac_prod_eq_sum_snd _
      _ = (∑ _y : J, (1 - 1 / (Fintype.card J : ℝ)) ^ N) / Fintype.card J := by
          rw [Finset.sum_congr rfl fun y _ => hfib y]
      _ = (1 - 1 / (Fintype.card J : ℝ)) ^ N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
  have h := frac_not (fun q : (Fin N → J) × J => ∃ n, q.1 n = q.2)
  rw [hnot] at h
  linarith

@[blueprint "lem:pos-window-one-seen-frac"
  (statement := /-- For independent uniform training and test theorems, the probability
    that every block $x_i$ of the test theorem occurs at the same position $i$ of some
    training theorem is $\bigl(1-(1-1/n)^N\bigr)^m$: the $m$ positions are independent. -/)]
theorem posWindow_one_seen_frac [Fintype J] [Nonempty J] (m N : ℕ) :
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => RepSeen (posWindow 1) p.1 p.2)
      = (1 - (1 - 1 / (Fintype.card J : ℝ)) ^ N) ^ m := by
  /-- Step 1. Regroup the coordinates by position: a pair (training theorems, test theorem)
  is a family, indexed by the position $i$, of pairs (the $N$ training blocks at position
  $i$, the test block at position $i$). -/
  let e : (Fin N → Fin m → J) × (Fin m → J) ≃ (Fin m → (Fin N → J) × J) :=
    { toFun := fun p i => (fun n => p.1 n i, p.2 i)
      invFun := fun f => (fun n i => (f i).1 n, fun i => (f i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) => RepSeen (posWindow 1) p.1 p.2)
      = frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
          ∀ i, ∃ n, (e p i).1 n = (e p i).2) := by
    congr 1
    funext p
    exact propext (repSeen_posWindow_one_iff p.1 p.2)
  have h2 := frac_comp_equiv e
    (fun f : Fin m → (Fin N → J) × J => ∀ i, ∃ n, (f i).1 n = (f i).2)
  /-- Step 2. The positions are independent and each contributes $1-(1-1/n)^N$. -/
  have h3 := frac_forall_pi (ι := Fin m) (fun q : (Fin N → J) × J => ∃ n, q.1 n = q.2)
  rw [Fintype.card_fin, frac_exists_coord_eq] at h3
  rw [h1, h2, h3]

@[blueprint "thm:pos-window-one-exact"
  (statement := /-- \emph{Exact success probability without sharing across positions.} Let
    the $N$ training theorems and the test theorem be independent and uniform on
    $\mathcal J^m$, $n=|\mathcal J|\ge 1$, and let $\theta$ be any rule table. The prover of
    the memorizing learner on the pairs (position, active block), i.e.\ on
    $W^{\mathrm{pos}}_1$, proves the test theorem with probability exactly
    \[
      \Bigl(1-\Bigl(1-\frac1n\Bigr)^{N}\Bigr)^{m} .
    \]
    Hence its threshold for success probability $1-\delta$ is
    $\log\bigl(1-(1-\delta)^{1/m}\bigr)/\log(1-1/n)$. -/)]
theorem posWindow_one_mem_success [Fintype J] [Nonempty J] [DecidableEq J] [DecidableEq A]
    (m N : ℕ) (θ : J → A) :
    frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
        RepLearnerSucc (posWindow 1) memLearner θ p.1 p.2)
      = (1 - (1 - 1 / (Fintype.card J : ℝ)) ^ N) ^ m := by
  have h1 : frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
      RepLearnerSucc (posWindow 1) memLearner θ p.1 p.2)
      = frac (fun p : (Fin N → Fin m → J) × (Fin m → J) =>
          RepSeen (posWindow 1) p.1 p.2) := by
    congr 1
    funext p
    exact propext (repLearnerSucc_memLearner_iff (posWindow_head Nat.one_pos) θ p.1 p.2)
  rw [h1, posWindow_one_seen_frac]

end LeanStatProve.Hier
