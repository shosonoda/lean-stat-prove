import LeanStatProve.Hier.Setting.GraphPrice
import LeanStatProve.Hier.ContextSeparation

/-!
# The price of predicting the decomposition

Theorem statements are opaque tokens `y : Y`; the teacher's decomposition into `m` blocks
with types in `J` (`n = |J|`) is a hidden bijection `dec : Y ≃ (Fin m → J)`, so `|Y| = n ^ m`.
The block-local exact-match prover has to predict the decomposition of the test statement
with a graph predictor chosen from a finite class `g : ι → Y → (Fin m → J)` by a selection
rule that is consistent with the training statements. Training and test statements are
uniform and independent, and the rule table `θ : J → A` (`K = |A|`) is uniform.

* `graph_pick_error_le`: a consistent selection rule predicts the decomposition of the test
  statement wrongly with probability at most `t + |ι| (1 - t) ^ N`, for every `t ∈ [0, 1]`.
* `graph_hier_failure_le`: the block-local exact-match prover with the learned graph
  predictor fails with probability at most
  `t + |ι| (1 - t) ^ N + m (1 - 1 / n) ^ (N m)`.
* `flat_token_lower_bound`: every flat exact-match prover on opaque statements that may try
  `B` actions at an unseen statement succeeds with probability at most `N / n ^ m + B / K`.
* `graph_priced_separation`: the sample thresholds, `(1 - δ - B / K) n ^ m ≤ N` against
  `N ≥ max ((3 / δ) log (3 |ι| / δ)) ((n / m) log (3 m / δ))`.

So the graph predictor costs about `(3 / δ) log (3 |ι| / δ)` training statements, and the
advantage of the decomposed representation survives when `log |ι|` is small compared with
`δ n ^ m`.
-/

namespace LeanStatProve.Hier

/-! ### Counting with `frac` (complements) -/

section Frac

variable {α Y Z ι : Type*}

@[blueprint "lem:frac-eq-zero"
  (statement := /-- If no point of the finite type $\alpha$ satisfies $p$, then
    $\mathrm{frac}(p)=0$. -/)]
theorem frac_eq_zero_of_forall_not [Fintype α] {p : α → Prop} (h : ∀ a, ¬ p a) :
    frac p = 0 := by
  have hempty : IsEmpty {a // p a} := ⟨fun x => h x.1 x.2⟩
  unfold frac
  rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

@[blueprint "lem:frac-add-not-le"
  (statement := /-- For a predicate $p$ on a finite type,
    $\mathrm{frac}(p)+\mathrm{frac}(\lnot p)\le 1$ (with equality if the type is
    nonempty). -/)]
theorem frac_add_frac_not_le_one [Fintype α] (p : α → Prop) :
    frac p + frac (fun a => ¬ p a) ≤ 1 := by
  classical
  rw [frac_eq_sum p, frac_eq_sum (fun a => ¬ p a), ← add_div, ← Finset.sum_add_distrib]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun a _ => ?_).trans ?_
  · by_cases hp : p a <;> simp [hp]
  · simp

@[blueprint "lem:consistent-pac-count"
  (statement := /-- \emph{Realizable PAC bound, counting form.} Let
    $(h_i)_{i\in\iota}$ be a finite class of maps $\mathcal Y\to\mathcal Z$ on a finite set
    $\mathcal Y$, let $f:\mathcal Y\to\mathcal Z$ be a target, and let
    $\mathrm{pick}:\mathcal Y^N\to\iota$ be consistent:
    $h_{\mathrm{pick}(y_1,\dots,y_N)}(y_n)=f(y_n)$ for all samples and all $n$. For
    independent uniform $y_1,\dots,y_N,y$ and every $t\in[0,1]$,
    \[
      \mathbb P\bigl(h_{\mathrm{pick}(y_1,\dots,y_N)}(y)\ne f(y)\bigr)
        \le t+|\iota|\,(1-t)^N .
    \] -/)]
theorem frac_pick_ne_le [Fintype Y] [Fintype ι] {N : ℕ} (h : ι → Y → Z) (f : Y → Z)
    (pick : (Fin N → Y) → ι) (hpick : ∀ (ys : Fin N → Y) (n : Fin N), h (pick ys) (ys n) = f (ys n))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    frac (fun p : (Fin N → Y) × Y => h (pick p.1) p.2 ≠ f p.2)
      ≤ t + (Fintype.card ι : ℝ) * (1 - t) ^ N := by
  have h1t : (0 : ℝ) ≤ 1 - t := by linarith
  have hpow : (0 : ℝ) ≤ (1 - t) ^ N := pow_nonneg h1t N
  have hcard : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * (1 - t) ^ N :=
    mul_nonneg (Nat.cast_nonneg _) hpow
  /-- Step 1. Write $\varepsilon_i:=\mathbb P_y(h_i(y)\ne f(y))$ for the error of the
  predictor $i$. For every fixed sample, the event that the selected predictor has
  $\varepsilon_{\mathrm{pick}}\le t$ and errs at the test point $y$ has probability at most
  $t$ over $y$: it is empty if $\varepsilon_{\mathrm{pick}}>t$ and has probability
  $\varepsilon_{\mathrm{pick}}\le t$ otherwise. -/
  have hP : frac (fun p : (Fin N → Y) × Y =>
      frac (fun y : Y => h (pick p.1) y ≠ f y) ≤ t ∧ h (pick p.1) p.2 ≠ f p.2) ≤ t := by
    refine frac_le_of_forall_fst ht0 fun ys => ?_
    by_cases hys : frac (fun y : Y => h (pick ys) y ≠ f y) ≤ t
    · have hle : frac (fun y : Y =>
          frac (fun y' : Y => h (pick ys) y' ≠ f y') ≤ t ∧ h (pick ys) y ≠ f y)
          ≤ frac (fun y : Y => h (pick ys) y ≠ f y) := frac_mono fun y hy => hy.2
      exact hle.trans hys
    · have hzero : frac (fun y : Y =>
          frac (fun y' : Y => h (pick ys) y' ≠ f y') ≤ t ∧ h (pick ys) y ≠ f y) = 0 :=
        frac_eq_zero_of_forall_not fun y hy => hys hy.1
      exact hzero.le.trans ht0
  /-- Step 2. Fix a predictor $i$ with $\varepsilon_i>t$. The $N$ independent uniform
  training points all avoid the disagreement set of $h_i$ and $f$ with probability
  $\mathbb P_y(h_i(y)=f(y))^N\le(1-\varepsilon_i)^N\le(1-t)^N$. -/
  have hQi : ∀ i : ι, frac (fun ys : Fin N → Y =>
      t < frac (fun y : Y => h i y ≠ f y) ∧ ∀ n, h i (ys n) = f (ys n)) ≤ (1 - t) ^ N := by
    intro i
    by_cases hi : t < frac (fun y : Y => h i y ≠ f y)
    · have hle : frac (fun ys : Fin N → Y =>
          t < frac (fun y : Y => h i y ≠ f y) ∧ ∀ n, h i (ys n) = f (ys n))
          ≤ frac (fun ys : Fin N → Y => ∀ n, h i (ys n) = f (ys n)) :=
        frac_mono fun ys hys => hys.2
      have hpi : frac (fun ys : Fin N → Y => ∀ n, h i (ys n) = f (ys n))
          = frac (fun y : Y => h i y = f y) ^ N := by
        have hprod := frac_forall_pi (ι := Fin N) (fun y : Y => h i y = f y)
        rw [Fintype.card_fin] at hprod
        exact hprod
      have hcompl : frac (fun y : Y => h i y = f y) + frac (fun y : Y => h i y ≠ f y) ≤ 1 :=
        frac_add_frac_not_le_one (fun y : Y => h i y = f y)
      have hbase : frac (fun y : Y => h i y = f y) ≤ 1 - t := by linarith
      have hpowle : frac (fun y : Y => h i y = f y) ^ N ≤ (1 - t) ^ N :=
        pow_le_pow_left₀ (frac_nonneg _) hbase N
      exact hle.trans (hpi.le.trans hpowle)
    · have hzero : frac (fun ys : Fin N → Y =>
          t < frac (fun y : Y => h i y ≠ f y) ∧ ∀ n, h i (ys n) = f (ys n)) = 0 :=
        frac_eq_zero_of_forall_not fun ys hys => hi hys.1
      exact hzero.le.trans hpow
  /-- Step 3. By the union bound over the class, the event that some predictor with
  $\varepsilon_i>t$ agrees with $f$ on all training points has probability at most
  $|\iota|\,(1-t)^N$. -/
  have hQ : frac (fun p : (Fin N → Y) × Y =>
      ∃ i, t < frac (fun y : Y => h i y ≠ f y) ∧ ∀ n, h i (p.1 n) = f (p.1 n))
      ≤ (Fintype.card ι : ℝ) * (1 - t) ^ N := by
    refine frac_le_of_forall_snd hcard fun y => ?_
    have hunion : frac (fun ys : Fin N → Y =>
        ∃ i, t < frac (fun y : Y => h i y ≠ f y) ∧ ∀ n, h i (ys n) = f (ys n))
        ≤ ∑ i : ι, frac (fun ys : Fin N → Y =>
          t < frac (fun y : Y => h i y ≠ f y) ∧ ∀ n, h i (ys n) = f (ys n)) :=
      frac_exists_le fun (i : ι) (ys : Fin N → Y) =>
        t < frac (fun y : Y => h i y ≠ f y) ∧ ∀ n, h i (ys n) = f (ys n)
    have hsum : ∑ i : ι, frac (fun ys : Fin N → Y =>
        t < frac (fun y : Y => h i y ≠ f y) ∧ ∀ n, h i (ys n) = f (ys n))
        ≤ ∑ _i : ι, (1 - t) ^ N := Finset.sum_le_sum fun i _ => hQi i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    exact hunion.trans hsum
  /-- Step 4. If the selected predictor errs at the test point, then either its error is
  at most $t$ (the event of Step 1), or it is a predictor with $\varepsilon_i>t$ that agrees
  with $f$ on all training points, by consistency (the event of Step 3). The union bound
  gives the claim. -/
  have hsub : frac (fun p : (Fin N → Y) × Y => h (pick p.1) p.2 ≠ f p.2)
      ≤ frac (fun p : (Fin N → Y) × Y =>
        (frac (fun y : Y => h (pick p.1) y ≠ f y) ≤ t ∧ h (pick p.1) p.2 ≠ f p.2) ∨
        ∃ i, t < frac (fun y : Y => h i y ≠ f y) ∧ ∀ n, h i (p.1 n) = f (p.1 n)) := by
    refine frac_mono fun p hp => ?_
    by_cases hle : frac (fun y : Y => h (pick p.1) y ≠ f y) ≤ t
    · exact Or.inl ⟨hle, hp⟩
    · exact Or.inr ⟨pick p.1, not_le.mp hle, fun n => hpick p.1 n⟩
  have hor := frac_or_le
    (fun p : (Fin N → Y) × Y =>
      frac (fun y : Y => h (pick p.1) y ≠ f y) ≤ t ∧ h (pick p.1) p.2 ≠ f p.2)
    (fun p : (Fin N → Y) × Y =>
      ∃ i, t < frac (fun y : Y => h i y ≠ f y) ∧ ∀ n, h i (p.1 n) = f (p.1 n))
  exact hsub.trans (hor.trans (add_le_add hP hQ))

@[blueprint "lem:pac-sample-threshold"
  (statement := /-- \emph{Sample threshold of the realizable PAC bound.} Let $c>0$,
    $0<\eta\le 1$ and $N\ge\frac1\eta\log\frac c\eta$. Then $c\,(1-\eta)^N\le\eta$. -/)]
theorem mul_one_sub_pow_le_of_log_le {c η : ℝ} {N : ℕ} (hc : 0 < c) (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hN : 1 / η * Real.log (c / η) ≤ N) : c * (1 - η) ^ N ≤ η := by
  have hbase : (0 : ℝ) ≤ 1 - η := by linarith
  have hcη : (0 : ℝ) < c / η := div_pos hc hη0
  /-- Since $0\le 1-\eta\le e^{-\eta}$, we have $(1-\eta)^N\le e^{-N\eta}$. -/
  have h1 : 1 - η ≤ Real.exp (-η) := by
    have := Real.add_one_le_exp (-η)
    linarith
  /-- The assumption gives $\log\frac c\eta\le N\eta$, hence
  $e^{-N\eta}\le e^{-\log(c/\eta)}=\eta/c$. -/
  have hlog : Real.log (c / η) ≤ (N : ℝ) * η := by
    have hmul := mul_le_mul_of_nonneg_right hN hη0.le
    have e : ∀ L : ℝ, 1 / η * L * η = L := fun L => by
      rw [mul_right_comm, one_div_mul_cancel hη0.ne', one_mul]
    rw [e] at hmul
    exact hmul
  have hexp : (1 - η) ^ N ≤ η / c :=
    calc (1 - η) ^ N ≤ Real.exp (-η) ^ N := pow_le_pow_left₀ hbase h1 N
      _ = Real.exp ((N : ℝ) * (-η)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-Real.log (c / η)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [mul_neg]
        exact neg_le_neg hlog
      _ = (c / η)⁻¹ := by rw [Real.exp_neg, Real.exp_log hcη]
      _ = η / c := inv_div _ _
  calc c * (1 - η) ^ N ≤ c * (η / c) := mul_le_mul_of_nonneg_left hexp hc.le
    _ = η := mul_div_cancel₀ η hc.ne'

end Frac

variable {Y J A ι : Type*}

/-! ### The graph predictor -/

@[blueprint "lem:graph-realizable-consistent"
  (statement := /-- If the graph-predictor class is realizable, a consistent selection rule
    exists (for instance the constant rule that returns the teacher's decomposition; any
    rule that returns a predictor without error on the training statements is
    consistent). -/)]
theorem exists_graphConsistent_of_realizable {m N : ℕ} {g : ι → Y → Fin m → J}
    {dec : Y ≃ (Fin m → J)} (hreal : GraphRealizable g dec) :
    ∃ pick : (Fin N → Y) → ι, GraphConsistent g dec pick := by
  obtain ⟨i₀, hi₀⟩ := hreal
  exact ⟨fun _ => i₀, fun ys n => congrFun hi₀ (ys n)⟩

@[blueprint "thm:graph-pac"
  (statement := /-- \emph{Error of the learned graph predictor.} Let the $N$ training
    statements and the test statement $y$ be independent and uniform on $\mathcal Y$, and
    let $\mathrm{pick}$ be a consistent selection rule for the finite graph-predictor class
    $(g_i)_{i\in\iota}$. For every $t\in[0,1]$,
    \[
      \mathbb P\bigl(g_{\mathrm{pick}(y_1,\dots,y_N)}(y)\ne\mathrm{dec}(y)\bigr)
        \le t+|\iota|\,(1-t)^N .
    \] -/)]
theorem graph_pick_error_le [Fintype Y] [Fintype ι] {m N : ℕ} (g : ι → Y → Fin m → J)
    (dec : Y ≃ (Fin m → J)) (pick : (Fin N → Y) → ι) (hpick : GraphConsistent g dec pick)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    frac (fun p : (Fin N → Y) × Y => g (pick p.1) p.2 ≠ dec p.2)
      ≤ t + (Fintype.card ι : ℝ) * (1 - t) ^ N :=
  /- The counting form of the realizable PAC bound with target $f=\mathrm{dec}$. -/
  frac_pick_ne_le g (⇑dec) pick hpick ht0 ht1

/-! ### The hierarchical prover with a learned graph -/

@[blueprint "lem:not-graph-hier-succ"
  (statement := /-- The block-local exact-match prover with a learned graph predictor fails
    on $y$ if and only if the predicted decomposition of $y$ is wrong or some block type of
    $\mathrm{dec}(y)$ occurs in no training statement. -/)]
theorem not_graphHierSucc_iff {m N : ℕ} (g : ι → Y → Fin m → J) (pick : (Fin N → Y) → ι)
    (dec : Y ≃ (Fin m → J)) (ys : Fin N → Y) (y : Y) :
    ¬ GraphHierSucc g pick dec ys y ↔
      g (pick ys) y ≠ dec y ∨ ¬ HierExactSucc (fun n => dec (ys n)) (dec y) := by
  unfold GraphHierSucc
  exact not_and_or

@[blueprint "lem:frac-not-hier-dec"
  (statement := /-- \emph{Transport along the decomposition.} Since
    $\mathrm{dec}:\mathcal Y\to\mathcal J^m$ is a bijection, the map
    $((y_n)_n,y)\mapsto((\mathrm{dec}(y_n))_n,\mathrm{dec}(y))$ is a bijection of
    $\mathcal Y^N\times\mathcal Y$ onto $(\mathcal J^m)^N\times\mathcal J^m$. Hence the
    probability that some block type of $\mathrm{dec}(y)$ occurs in no $\mathrm{dec}(y_n)$,
    for uniform statements, equals the probability that some block type of a uniform test
    theorem $x\in\mathcal J^m$ occurs in none of $N$ uniform training theorems. -/)]
theorem frac_not_hierExactSucc_dec [Fintype Y] [Fintype J] {m N : ℕ}
    (dec : Y ≃ (Fin m → J)) :
    frac (fun p : (Fin N → Y) × Y => ¬ HierExactSucc (fun n => dec (p.1 n)) (dec p.2))
      = frac (fun q : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc q.1 q.2) :=
  frac_comp_equiv ((Equiv.piCongrRight fun _ : Fin N => dec).prodCongr dec)
    (fun q : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc q.1 q.2)

@[blueprint "lem:graph-hier-union"
  (statement := /-- \emph{Union bound for the two failure modes.} For uniform independent
    training statements and test statement,
    \[
      \mathbb P(\text{the prover with the learned graph fails})
        \le\mathbb P\bigl(g_{\mathrm{pick}}(y)\ne\mathrm{dec}(y)\bigr)
          +\mathbb P(\text{some block type of the test theorem was never seen}),
    \]
    where the last probability is the one of the model with visible decomposition
    (uniform theorems in $\mathcal J^m$). -/)]
theorem graph_hier_failure_le_add [Fintype Y] [Fintype J] {m N : ℕ}
    (g : ι → Y → Fin m → J) (pick : (Fin N → Y) → ι) (dec : Y ≃ (Fin m → J)) :
    frac (fun p : (Fin N → Y) × Y => ¬ GraphHierSucc g pick dec p.1 p.2)
      ≤ frac (fun p : (Fin N → Y) × Y => g (pick p.1) p.2 ≠ dec p.2)
        + frac (fun q : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc q.1 q.2) := by
  /-- Failure means that the predicted decomposition is wrong or that a block type was
  never seen; apply the union bound. -/
  have hsub : frac (fun p : (Fin N → Y) × Y => ¬ GraphHierSucc g pick dec p.1 p.2)
      ≤ frac (fun p : (Fin N → Y) × Y => g (pick p.1) p.2 ≠ dec p.2 ∨
        ¬ HierExactSucc (fun n => dec (p.1 n)) (dec p.2)) :=
    frac_mono fun p hp => (not_graphHierSucc_iff g pick dec p.1 p.2).mp hp
  have hor : frac (fun p : (Fin N → Y) × Y => g (pick p.1) p.2 ≠ dec p.2 ∨
        ¬ HierExactSucc (fun n => dec (p.1 n)) (dec p.2))
      ≤ frac (fun p : (Fin N → Y) × Y => g (pick p.1) p.2 ≠ dec p.2)
        + frac (fun p : (Fin N → Y) × Y =>
          ¬ HierExactSucc (fun n => dec (p.1 n)) (dec p.2)) :=
    frac_or_le
      (fun p : (Fin N → Y) × Y => g (pick p.1) p.2 ≠ dec p.2)
      (fun p : (Fin N → Y) × Y => ¬ HierExactSucc (fun n => dec (p.1 n)) (dec p.2))
  /-- Transport the second event along the bijection $\mathrm{dec}$. -/
  have htr := frac_not_hierExactSucc_dec (N := N) dec
  exact hsub.trans (hor.trans (add_le_add le_rfl htr.le))

@[blueprint "thm:graph-priced-hier"
  (statement := /-- \emph{Upper bound for the block-local exact-match prover with a learned
    graph predictor.} Let the $N$ training statements and the test statement be independent
    and uniform on $\mathcal Y$, $n=|\mathcal J|\ge 1$, and let $\mathrm{pick}$ be a
    consistent selection rule for the finite class $(g_i)_{i\in\iota}$. For every
    $t\in[0,1]$,
    \[
      \mathbb P(\text{the prover fails})
        \le t+|\iota|\,(1-t)^N+m\Bigl(1-\frac1n\Bigr)^{Nm} .
    \]
    The first two terms are the price of predicting the decomposition. -/)]
theorem graph_hier_failure_le [Fintype Y] [Fintype J] [Fintype ι] [Nonempty J] {m N : ℕ}
    (g : ι → Y → Fin m → J) (dec : Y ≃ (Fin m → J)) (pick : (Fin N → Y) → ι)
    (hpick : GraphConsistent g dec pick) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    frac (fun p : (Fin N → Y) × Y => ¬ GraphHierSucc g pick dec p.1 p.2)
      ≤ t + (Fintype.card ι : ℝ) * (1 - t) ^ N
        + (m : ℝ) * (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m) := by
  classical
  /-- Step 1. The failure probability is at most the probability of a wrong predicted
  decomposition plus the probability of an unseen block type. -/
  have hadd := graph_hier_failure_le_add g pick dec
  /-- Step 2. The first term is at most $t+|\iota|\,(1-t)^N$ by the bound on the error of
  the learned graph predictor. -/
  have hgraph := graph_pick_error_le g dec pick hpick ht0 ht1
  /-- Step 3. The second term is at most $m(1-1/n)^{Nm}$ by the upper bound for the
  block-local exact-match prover with visible decomposition. -/
  have hhier := (hier_exact_upper_bound (J := J) m N).1
  exact hadd.trans (add_le_add hgraph hhier)

/-! ### The flat prover on opaque statements -/

@[blueprint "lem:card-statements"
  (statement := /-- Since $\mathrm{dec}:\mathcal Y\to\mathcal J^m$ is a bijection,
    $|\mathcal Y|=n^m$, $n=|\mathcal J|$. -/)]
theorem card_eq_pow_of_dec [Fintype Y] [Fintype J] {m : ℕ} (dec : Y ≃ (Fin m → J)) :
    Fintype.card Y = Fintype.card J ^ m := by
  have hX : Fintype.card (Fin m → J) = Fintype.card J ^ m := by simp
  rw [Fintype.card_congr dec, hX]

@[blueprint "thm:graph-priced-flat"
  (statement := /-- \emph{Lower bound for flat exact-match provers on opaque statements.}
    Let $m\ge 1$, let the rule table $\theta$ be uniform on $\mathcal A^{\mathcal J}$, and
    let the $N$ training statements and the test statement be independent and uniform on
    $\mathcal Y$. For every family of default lists $d$ with $|d(y)|\le B$,
    \[
      \mathbb P(\text{the flat exact-match prover succeeds})
        \le\frac{N}{|\mathcal Y|}+\frac{B}{K},
      \qquad |\mathcal Y|=n^m,\ n=|\mathcal J|,\ K=|\mathcal A| .
    \]
    Indeed the test statement occurs among the training statements with probability at
    most $N/|\mathcal Y|$; otherwise the prover must hit $\theta(\mathrm{dec}(y)_0)$, which
    is uniform and independent of everything it has seen, with one of at most $B$
    tries. -/)]
theorem flat_token_lower_bound [Fintype Y] [Fintype J] [DecidableEq J] [Fintype A]
    {m N B : ℕ} (hm : 0 < m) (dec : Y ≃ (Fin m → J)) (d : Y → Finset A)
    (hd : ∀ y, (d y).card ≤ B) :
    frac (fun p : (J → A) × (Fin N → Y) × Y => FlatTokenSucc d p.1 dec hm p.2.1 p.2.2)
        ≤ (N : ℝ) / Fintype.card Y + (B : ℝ) / Fintype.card A ∧
      Fintype.card Y = Fintype.card J ^ m := by
  refine ⟨?_, card_eq_pow_of_dec dec⟩
  have hc1 : (0 : ℝ) ≤ (N : ℝ) / Fintype.card Y := by positivity
  have hc2 : (0 : ℝ) ≤ (B : ℝ) / Fintype.card A := by positivity
  /-- Step 1. The test statement $y$ is one of the $N$ training statements with
  probability at most $N/|\mathcal Y|$: for fixed $\theta$ and fixed training statements,
  at most $N$ of the $|\mathcal Y|$ values of $y$ qualify. -/
  have h1 : frac (fun p : (J → A) × (Fin N → Y) × Y => ∃ n, p.2.1 n = p.2.2)
      ≤ (N : ℝ) / Fintype.card Y := by
    refine frac_le_of_forall_fst hc1 fun θ => ?_
    refine frac_le_of_forall_fst hc1 fun ys => ?_
    exact frac_exists_eq_le (ys : Fin N → Y)
  /-- Step 2. The default list of the test statement contains
  $\theta(\mathrm{dec}(y)_0)$ with probability at most $B/K$: for fixed training and test
  statements the list $d(y)$ is fixed, has at most $B$ elements, and
  $\theta(\mathrm{dec}(y)_0)$ is uniform on $\mathcal A$. -/
  have h2 : frac (fun p : (J → A) × (Fin N → Y) × Y =>
      p.1 (dec p.2.2 ⟨0, hm⟩) ∈ d p.2.2) ≤ (B : ℝ) / Fintype.card A := by
    refine frac_le_of_forall_snd hc2 fun b => ?_
    refine (frac_eval_mem_le (dec b.2 ⟨0, hm⟩) (d b.2)).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd _) (Nat.cast_nonneg _)
  /-- Step 3. Success is the union of the two events, so the union bound gives the
  claim. -/
  have h3 : frac (fun p : (J → A) × (Fin N → Y) × Y =>
      FlatTokenSucc d p.1 dec hm p.2.1 p.2.2)
      ≤ frac (fun p : (J → A) × (Fin N → Y) × Y =>
        (∃ n, p.2.1 n = p.2.2) ∨ p.1 (dec p.2.2 ⟨0, hm⟩) ∈ d p.2.2) :=
    frac_mono fun p hp => hp
  have h4 := frac_or_le
    (fun p : (J → A) × (Fin N → Y) × Y => ∃ n, p.2.1 n = p.2.2)
    (fun p : (J → A) × (Fin N → Y) × Y => p.1 (dec p.2.2 ⟨0, hm⟩) ∈ d p.2.2)
  exact h3.trans (h4.trans (add_le_add h1 h2))

@[blueprint "thm:graph-priced-flat-exists"
  (statement := /-- \emph{Worst-case form.} For every family of default lists $d$ with
    $|d(y)|\le B$ there is a rule table $\theta$ for which the flat exact-match prover on
    opaque statements succeeds with probability at most $N/|\mathcal Y|+B/K$ over the
    training and test statements. -/)]
theorem exists_table_flat_token_le [Fintype Y] [Fintype J] [DecidableEq J] [Fintype A]
    [Nonempty A] {m N B : ℕ} (hm : 0 < m) (dec : Y ≃ (Fin m → J)) (d : Y → Finset A)
    (hd : ∀ y, (d y).card ≤ B) :
    ∃ θ : J → A,
      frac (fun p : (Fin N → Y) × Y => FlatTokenSucc d θ dec hm p.1 p.2)
        ≤ (N : ℝ) / Fintype.card Y + (B : ℝ) / Fintype.card A := by
  /-- The probability over $(\theta,\text{training},\text{test})$ is the average over
  $\theta$ of the probabilities over $(\text{training},\text{test})$, so some rule table
  $\theta$ is at most the average, which is bounded by the lower-bound theorem. -/
  obtain ⟨θ, hθ⟩ := exists_frac_fst_le
    (fun p : (J → A) × (Fin N → Y) × Y => FlatTokenSucc d p.1 dec hm p.2.1 p.2.2)
  exact ⟨θ, hθ.trans (flat_token_lower_bound hm dec d hd).1⟩

/-! ### The separation with the graph predictor priced in -/

@[blueprint "thm:graph-priced-separation"
  (statement := /-- \emph{Sample-complexity separation with the graph predictor priced
    in.} Statements are opaque tokens with a hidden bijective decomposition
    $\mathrm{dec}:\mathcal Y\to\mathcal J^m$, $n=|\mathcal J|\ge 1$, $m\ge 1$,
    $K=|\mathcal A|$, a search budget of $B$ tries at an unseen statement, and
    $0<\delta\le 1$.
    \begin{enumerate}
      \item If a flat exact-match prover succeeds with probability at least $1-\delta$
        (on average over the rule table), then $N\ge(1-\delta-B/K)\,n^m$.
      \item Let $\mathrm{pick}$ be a consistent selection rule for a finite
        graph-predictor class $(g_i)_{i\in\iota}$. If
        $|\iota|\,(1-\delta/3)^N\le\delta/3$ and $m(1-1/n)^{Nm}\le\delta/3$, the
        block-local exact-match prover with the learned graph predictor succeeds with
        probability at least $1-\delta$.
      \item Both conditions of (2) hold, hence the conclusion of (2), as soon as
        \[
          N\ge\max\Bigl\{\frac3\delta\log\frac{3|\iota|}{\delta},\
            \frac nm\log\frac{3m}{\delta}\Bigr\}.
        \]
    \end{enumerate}
    So predicting the decomposition costs about $\frac3\delta\log\frac{3|\iota|}\delta$
    training statements. The exponential advantage over the flat threshold of order $n^m$
    survives when $\log|\iota|$ is small compared with $\delta\,n^m$; for the class of all
    maps $\mathcal Y\to\mathcal J^m$, where $\log|\iota|=n^m\,m\log n$, it does not. -/)]
theorem graph_priced_separation [Fintype Y] [Fintype J] [DecidableEq J] [Fintype A]
    [Fintype ι] [Nonempty J] {m N B : ℕ} (hm : 0 < m) (dec : Y ≃ (Fin m → J)) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ d : Y → Finset A, (∀ y, (d y).card ≤ B) →
        1 - δ ≤ frac (fun p : (J → A) × (Fin N → Y) × Y =>
          FlatTokenSucc d p.1 dec hm p.2.1 p.2.2) →
        (1 - δ - (B : ℝ) / Fintype.card A) * (Fintype.card J : ℝ) ^ m ≤ N) ∧
      (∀ (g : ι → Y → Fin m → J) (pick : (Fin N → Y) → ι), GraphConsistent g dec pick →
        (Fintype.card ι : ℝ) * (1 - δ / 3) ^ N ≤ δ / 3 →
        (m : ℝ) * (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m) ≤ δ / 3 →
        frac (fun p : (Fin N → Y) × Y => ¬ GraphHierSucc g pick dec p.1 p.2) ≤ δ) ∧
      (∀ (g : ι → Y → Fin m → J) (pick : (Fin N → Y) → ι), GraphConsistent g dec pick →
        3 / δ * Real.log (3 * (Fintype.card ι : ℝ) / δ) ≤ N →
        (Fintype.card J : ℝ) / m * Real.log (3 * (m : ℝ) / δ) ≤ N →
        frac (fun p : (Fin N → Y) × Y => ¬ GraphHierSucc g pick dec p.1 p.2) ≤ δ) := by
  have hn : (0 : ℝ) < Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
  have hδ3 : (0 : ℝ) < δ / 3 := by linarith
  have ht1 : δ / 3 ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro d hd hsucc
    /-- Part 1. By the lower bound and $|\mathcal Y|=n^m$,
    $1-\delta\le N/n^m+B/K$; multiply by $n^m>0$. -/
    have hub := flat_token_lower_bound (N := N) hm dec d hd
    have hpow : (0 : ℝ) < (Fintype.card J : ℝ) ^ m := pow_pos hn m
    have hY : (Fintype.card Y : ℝ) = (Fintype.card J : ℝ) ^ m := by
      rw [hub.2, Nat.cast_pow]
    have hle : frac (fun p : (J → A) × (Fin N → Y) × Y =>
        FlatTokenSucc d p.1 dec hm p.2.1 p.2.2)
        ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m + (B : ℝ) / Fintype.card A := by
      rw [← hY]
      exact hub.1
    have h1 : 1 - δ - (B : ℝ) / Fintype.card A ≤ (N : ℝ) / (Fintype.card J : ℝ) ^ m := by
      linarith
    exact (le_div_iff₀ hpow).mp h1
  · intro g pick hpick hG hH
    /-- Part 2. Apply the upper bound with $t=\delta/3$; each of the three terms is at
    most $\delta/3$. -/
    have hub := graph_hier_failure_le g dec pick hpick hδ3.le ht1
    have hsum : δ / 3 + (Fintype.card ι : ℝ) * (1 - δ / 3) ^ N
        + (m : ℝ) * (1 - 1 / (Fintype.card J : ℝ)) ^ (N * m) ≤ δ / 3 + δ / 3 + δ / 3 :=
      add_le_add (add_le_add le_rfl hG) hH
    exact hub.trans (hsum.trans (by linarith))
  · intro g pick hpick hNG hNH
    /-- Part 3, graph term. A consistent selection rule exists only if the class is
    nonempty, so $|\iota|\ge 1$, and the sample threshold of the realizable PAC bound with
    $c=|\iota|$, $\eta=\delta/3$ gives $|\iota|\,(1-\delta/3)^N\le\delta/3$. -/
    have hι : (0 : ℝ) < Fintype.card ι := by
      have hY : Nonempty Y := ⟨dec.symm fun _ => Classical.arbitrary J⟩
      have hne : Nonempty ι := ⟨pick fun _ => Classical.arbitrary Y⟩
      exact_mod_cast (Fintype.card_pos (α := ι))
    have hG : (Fintype.card ι : ℝ) * (1 - δ / 3) ^ N ≤ δ / 3 := by
      refine mul_one_sub_pow_le_of_log_le hι hδ3 ht1 ?_
      have e1 : (1 : ℝ) / (δ / 3) = 3 / δ := by rw [div_div_eq_mul_div, one_mul]
      have e2 : (Fintype.card ι : ℝ) / (δ / 3) = 3 * (Fintype.card ι : ℝ) / δ := by
        rw [div_div_eq_mul_div, mul_comm]
      rw [e1, e2]
      exact hNG
    /-- Part 3, block term. By the threshold of the model with visible decomposition
    applied with failure level $\delta/3$, an unseen block type has probability at most
    $\delta/3$. -/
    have hH : frac (fun q : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc q.1 q.2)
        ≤ δ / 3 := by
      classical
      have hsep := (context_separation (J := J) (A := A) (N := N) (B := 0) hm hδ3).2
      refine hsep ?_
      have e : (m : ℝ) / (δ / 3) = 3 * (m : ℝ) / δ := by
        rw [div_div_eq_mul_div, mul_comm]
      rw [e]
      exact hNH
    /-- Part 3, conclusion. Union bound of the two failure modes, with $t=\delta/3$ in
    the bound on the error of the learned graph predictor. -/
    have hgraph := graph_pick_error_le g dec pick hpick hδ3.le ht1
    have hadd := graph_hier_failure_le_add g pick dec
    have hsum : frac (fun p : (Fin N → Y) × Y => g (pick p.1) p.2 ≠ dec p.2)
        + frac (fun q : (Fin N → Fin m → J) × (Fin m → J) => ¬ HierExactSucc q.1 q.2)
        ≤ δ / 3 + δ / 3 + δ / 3 :=
      add_le_add (hgraph.trans (add_le_add le_rfl hG)) hH
    exact hadd.trans (hsum.trans (by linarith))

end LeanStatProve.Hier
