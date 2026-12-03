import LeanStatProve.Hier.TopK

/-!
# Success guarantees for flat and hierarchical provers

* `DecisionProcess.measure_omitted_le_occ`: the probability that some teacher decision is
  omitted is at most the expected number of omitted decisions (the certificate omission
  bound of the minimal model).
* `flat_success` is `thm:flat-neurips` and `hier_success` is `thm:hier-neurips`. Search
  completeness (`ass:search-complete`) enters as the hypothesis that the failure event is
  contained in the omission event (and, for the hierarchical prover, the graph non-coverage
  event).
* Variants without a margin condition, in terms of the log-loss, for the unconditioned
  initial distribution, and for a prover with a fallback.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LeanStatProve.Hier

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Omission

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

@[blueprint "thm:omission-bound"
  (statement := /-- \emph{Certificate omission bound.} For a measurable decision process and
    lists $K(s)$ such that $\{(s,a):a\notin K(s)\}$ is measurable,
    \[
      \mathbb P\bigl(\exists i<L:\ A_i\notin K(S_i)\bigr)
        \le\mathbb E\bigl[\#\{i<L:\ A_i\notin K(S_i)\}\bigr]
        =\nu\bigl(\{(s,a):a\notin K(s)\}\bigr),
    \]
    where $\nu$ is the occurrence measure. No independence between the decisions is
    needed. -/)]
theorem DecisionProcess.measure_omitted_le_occ (Y : DecisionProcess Ω S A)
    (hY : Y.IsMeasurable) {K : S → Set A} (hK : MeasurableSet {z : S × A | z.2 ∉ K z.1}) :
    P (Y.omitted K) ≤ Y.occ P {z | z.2 ∉ K z.1} := by
  /-- Step 1. The omission event is the countable union over $i\in\mathbb N$ of the events
  $\{i<L\}\cap\{A_i\notin K(S_i)\}$. -/
  have hset : Y.omitted K
      = ⋃ i : ℕ, Y.dec i ⁻¹' {z | z.2 ∉ K z.1} ∩ {ω | i < Y.len ω} := by
    ext ω
    constructor
    · intro h
      obtain ⟨i, hi, h'⟩ : ∃ i, i < Y.len ω ∧ (Y.dec i ω).2 ∉ K (Y.dec i ω).1 := h
      exact Set.mem_iUnion.2 ⟨i, h', hi⟩
    · intro h
      obtain ⟨i, h', hi⟩ := Set.mem_iUnion.1 h
      exact (⟨i, hi, h'⟩ : ∃ i, i < Y.len ω ∧ (Y.dec i ω).2 ∉ K (Y.dec i ω).1)
  /-- Step 2. By the definition of the occurrence measure as a sum of pushforwards,
  $\nu(\{a\notin K(s)\})=\sum_i\mathbb P(i<L,\ A_i\notin K(S_i))$. -/
  have hocc : Y.occ P {z | z.2 ∉ K z.1}
      = ∑' i : ℕ, P (Y.dec i ⁻¹' {z | z.2 ∉ K z.1} ∩ {ω | i < Y.len ω}) := by
    rw [DecisionProcess.occ, Measure.sum_apply _ hK]
    refine tsum_congr fun i => ?_
    rw [Measure.map_apply (hY.dec i) hK, Measure.restrict_apply (hY.dec i hK)]
  /-- Step 3. Countable subadditivity (the union bound) of $\mathbb P$. -/
  rw [hset, hocc]
  exact measure_iUnion_le _

@[blueprint "thm:omission-dedup"
  (statement := /-- \emph{Deduplicated omission bound.} Let $Y$ be a certificate and let $Y'$
    be a second decision process that contains every decision of $Y$: for all $i<L$ there is
    $j<L'$ with $(S'_j,A'_j)=(S_i,A_i)$ (for example $Y'$ lists every distinct decision of $Y$
    once). Then
    \[
      \mathbb P\bigl(\exists i<L:\ A_i\notin K(S_i)\bigr)
        \le\mathbb E\bigl[\#\{j<L':\ A'_j\notin K(S'_j)\}\bigr].
    \]
    So the union bound may count \emph{distinct} decisions instead of occurrences: when the
    lists depend on the state only, copies of the same decision are omitted together, and
    the factor $L_{\mathrm{flat}}$ of the flat guarantee can be replaced by the number of
    distinct decisions. For literal copies of a subproof the flat and the hierarchical
    certificates then have the same number of decisions to learn; what remains different is
    the number of verifier calls. -/)]
theorem DecisionProcess.measure_omitted_le_occ_of_covered (Y Y' : DecisionProcess Ω S A)
    (hY' : Y'.IsMeasurable) {K : S → Set A} (hK : MeasurableSet {z : S × A | z.2 ∉ K z.1})
    (hcov : ∀ ω, ∀ i < Y.len ω, ∃ j < Y'.len ω, Y'.dec j ω = Y.dec i ω) :
    P (Y.omitted K) ≤ Y'.occ P {z | z.2 ∉ K z.1} := by
  /-- Every omitted decision of $Y$ is an omitted decision of $Y'$, so the omission event of
  $Y$ is contained in that of $Y'$; then apply the certificate omission bound to $Y'$. -/
  refine le_trans (measure_mono ?_) (Y'.measure_omitted_le_occ hY' hK)
  rintro ω ⟨i, hi, hom⟩
  obtain ⟨j, hj, hji⟩ := hcov ω i hi
  exact ⟨j, hj, by rw [hji]; exact hom⟩

end Omission

section MassOutside

variable {A : Type*} [Fintype A] [DecidableEq A]

@[blueprint "lem:mass-outside-bounds"
  (statement := /-- For a probability vector $p$ and a list $T$, the mass outside the list
    satisfies $0\le p(T^c)\le 1$. -/)]
theorem massOutside_mem_Icc {p : A → ℝ} (hp : IsPMF p) (T : Finset A) :
    0 ≤ massOutside p T ∧ massOutside p T ≤ 1 := by
  unfold massOutside
  refine ⟨Finset.sum_nonneg fun a _ => hp.nonneg a, ?_⟩
  calc ∑ a ∈ Tᶜ, p a ≤ ∑ a, p a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hp.nonneg a
    _ = 1 := hp.sum_eq_one

@[blueprint "lem:sum-compl-indicator"
  (statement := /-- For lists $K(s)\subseteq\mathcal A$ and a function $f(s,a)$ with values
    in a commutative monoid,
    $\sum_{a\notin K(s)}f(s,a)=\sum_{a\in\mathcal A}\mathbf 1\{a\notin K(s)\}\,f(s,a)$. -/)]
theorem sum_compl_eq_sum_indicator {S M : Type*} [AddCommMonoid M] (K : S → Finset A)
    (f : S → A → M) (s : S) :
    ∑ a ∈ (K s)ᶜ, f s a = ∑ a, {t | a ∉ K t}.indicator (fun t => f t a) s := by
  refine (Fintype.sum_ite_mem (K s)ᶜ fun a => f s a).symm.trans
    (Finset.sum_congr rfl fun a _ => ?_)
  by_cases h : a ∈ K s
  · have h1 : a ∉ (K s)ᶜ := fun hc => Finset.mem_compl.mp hc h
    have h2 : s ∉ {t | a ∉ K t} := fun hn => hn h
    rw [ite_eq_right h1, Set.indicator_of_notMem h2]
  · have h1 : a ∈ (K s)ᶜ := Finset.mem_compl.mpr h
    have h2 : s ∈ {t | a ∉ K t} := h
    rw [ite_eq_left h1, Set.indicator_of_mem h2]

end MassOutside

section MeasurableList

variable {S A : Type*} [MeasurableSpace S] [Fintype A] [DecidableEq A]

@[blueprint "lem:mass-outside-measurable"
  (statement := /-- If the kernel $q$ and the lists $K$ are measurable, then
    $s\mapsto q(K(s)^c\mid s)$ is measurable. -/)]
theorem MeasurableList.measurable_massOutside {K : S → Finset A} (hK : MeasurableList K)
    {q : S → A → ℝ} (hqm : ∀ a, Measurable fun s => q s a) :
    Measurable fun s => massOutside (q s) (K s) := by
  have h : (fun s => massOutside (q s) (K s))
      = fun s => ∑ a, {t | a ∉ K t}.indicator (fun t => q t a) s :=
    funext fun s => sum_compl_eq_sum_indicator K q s
  rw [h]
  exact Finset.measurable_sum _ fun a _ => (hqm a).indicator (hK a).compl

@[blueprint "lem:mass-outside-integrable"
  (statement := /-- If $q(\cdot\mid s)$ is a probability vector depending measurably on $s$
    and the lists $K$ are measurable, then $s\mapsto q(K(s)^c\mid s)$ is integrable with
    respect to every finite measure (it is measurable with values in $[0,1]$). -/)]
theorem MeasurableList.integrable_massOutside {K : S → Finset A} (hK : MeasurableList K)
    {μ : Measure S} [IsFiniteMeasure μ] {q : S → A → ℝ} (hq : ∀ s, IsPMF (q s))
    (hqm : ∀ a, Measurable fun s => q s a) :
    Integrable (fun s => massOutside (q s) (K s)) μ := by
  refine Integrable.of_bound (hK.measurable_massOutside hqm).aestronglyMeasurable 1
    (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (massOutside_mem_Icc (hq s) _).1]
  exact (massOutside_mem_Icc (hq s) _).2

end MeasurableList

section SettingAux

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [DecidableEq A]

@[blueprint "lem:setting-L-nonneg"
  (statement := /-- The average number of decisions of an imitation setting is nonnegative:
    $L=\mathbb E[\mathrm{len}]\ge 0$. -/)]
theorem ImitationSetting.L_nonneg (D : ImitationSetting P S A) : 0 ≤ D.L := by
  unfold ImitationSetting.L DecisionProcess.meanLen
  exact integral_nonneg fun _ => Nat.cast_nonneg _

end SettingAux

section Flat

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [DecidableEq A]

@[blueprint "lem:omitted-le"
  (statement := /-- In an imitation setting, the probability that some teacher decision is
    omitted from the student's top-$k$ lists is at most
    $L\cdot\mathbb P_{(S,A)\sim\mathcal D}(A\notin T_k(\pi(\cdot\mid S)))$. -/)]
theorem ImitationSetting.measureReal_omitted_le [IsProbabilityMeasure P]
    (D : ImitationSetting P S A) :
    P.real D.omitted ≤ D.L * omissionProb D.μ D.q D.TP := by
  have := D.μ_prob
  /-- Step 1. The set $\{(s,a):a\notin T_k(\pi(\cdot\mid s))\}$ is the finite disjoint union
  over $a\in\mathcal A$ of the measurable rectangles $\{s:a\notin T_k(\pi(\cdot\mid s))\}
  \times\{a\}$; in particular it is measurable. -/
  have hE : ∀ a : A, MeasurableSet {s : S | a ∉ D.TP s} := fun a => (D.TP_meas a).compl
  have hset : {z : S × A | z.2 ∉ (D.TP z.1 : Set A)}
      = ⋃ a : A, {s : S | a ∉ D.TP s} ×ˢ ({a} : Set A) := by
    ext z
    constructor
    · intro h
      exact Set.mem_iUnion.2 ⟨z.2, Set.mem_prod.2 ⟨h, Set.mem_singleton _⟩⟩
    · intro h
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 h
      have h2 : z.2 = a := (Set.mem_prod.1 ha).2
      have h1 : a ∉ D.TP z.1 := (Set.mem_prod.1 ha).1
      subst h2
      exact h1
  have hrect : ∀ a : A, MeasurableSet ({s : S | a ∉ D.TP s} ×ˢ ({a} : Set A)) :=
    fun a => (hE a).prod (measurableSet_singleton a)
  have hKmeas : MeasurableSet {z : S × A | z.2 ∉ (D.TP z.1 : Set A)} := by
    rw [hset]
    exact MeasurableSet.iUnion hrect
  have hdisj : Pairwise
      (Function.onFun Disjoint fun a : A => {s : S | a ∉ D.TP s} ×ˢ ({a} : Set A)) := by
    intro a b hab
    refine Set.disjoint_left.2 fun z hza hzb => hab ?_
    have h1 : z.2 = a := (Set.mem_prod.1 hza).2
    have h2 : z.2 = b := (Set.mem_prod.1 hzb).2
    exact h1.symm.trans h2
  /-- Step 2. The certificate omission bound: $\mathbb P(\text{omitted})\le
  \nu(\{(s,a):a\notin T_k(\pi(\cdot\mid s))\})$. -/
  have h1 : P D.omitted ≤ D.Y.occ P {z : S × A | z.2 ∉ (D.TP z.1 : Set A)} :=
    D.Y.measure_omitted_le_occ D.Y_meas (K := fun s => (D.TP s : Set A)) hKmeas
  /-- Step 3. $L\ge 0$, the function $s\mapsto q(T_k(\pi(\cdot\mid s))^c\mid s)$ is
  integrable with values in $[0,1]$, and so its integral is nonnegative. -/
  have hL : 0 ≤ D.L := D.L_nonneg
  have hint : Integrable (fun s => massOutside (D.q s) (D.TP s)) D.μ :=
    D.TP_meas.integrable_massOutside D.model.q_pmf D.model.q_meas
  have hnn : ∀ s, 0 ≤ massOutside (D.q s) (D.TP s) :=
    fun s => (massOutside_mem_Icc (D.model.q_pmf s) _).1
  have hom : 0 ≤ omissionProb D.μ D.q D.TP := integral_nonneg hnn
  have hm : ∀ a : A, Measurable
      ({t : S | a ∉ D.TP t}.indicator fun t => ENNReal.ofReal (D.q t a)) :=
    fun a => (ENNReal.measurable_ofReal.comp (D.model.q_meas a)).indicator (hE a)
  /-- Step 4. By the occurrence law, summing over the rectangles,
  $\nu(\{(s,a):a\notin T_k(\pi(\cdot\mid s))\})
  =L\sum_a\int_{\{a\notin T_k(\pi)\}}q(a\mid s)\,\mu(ds)
  =L\int q(T_k(\pi(\cdot\mid s))^c\mid s)\,\mu(ds)$. -/
  have h2 : D.Y.occ P {z : S × A | z.2 ∉ (D.TP z.1 : Set A)}
      = ENNReal.ofReal (D.L * omissionProb D.μ D.q D.TP) := by
    calc D.Y.occ P {z : S × A | z.2 ∉ (D.TP z.1 : Set A)}
        = ∑ a : A, D.Y.occ P ({s : S | a ∉ D.TP s} ×ˢ ({a} : Set A)) := by
          rw [hset, measure_iUnion hdisj hrect, tsum_fintype]
      _ = ∑ a : A, ENNReal.ofReal D.L
            * ∫⁻ s in {s : S | a ∉ D.TP s}, ENNReal.ofReal (D.q s a) ∂D.μ :=
          Finset.sum_congr rfl fun a _ => D.law a _ (hE a)
      _ = ENNReal.ofReal D.L * ∑ a : A, ∫⁻ s,
            {t : S | a ∉ D.TP t}.indicator (fun t => ENNReal.ofReal (D.q t a)) s ∂D.μ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [lintegral_indicator (hE a)]
      _ = ENNReal.ofReal D.L * ∫⁻ s, ∑ a : A,
            {t : S | a ∉ D.TP t}.indicator (fun t => ENNReal.ofReal (D.q t a)) s ∂D.μ := by
          rw [lintegral_finsetSum _ fun a _ => hm a]
      _ = ENNReal.ofReal D.L * ∫⁻ s, ENNReal.ofReal (massOutside (D.q s) (D.TP s)) ∂D.μ := by
          congr 1
          refine lintegral_congr fun s => ?_
          have hs := sum_compl_eq_sum_indicator D.TP (fun t a => ENNReal.ofReal (D.q t a)) s
          rw [← hs, massOutside,
            ENNReal.ofReal_sum_of_nonneg fun a _ => (D.model.q_pmf s).nonneg a]
      _ = ENNReal.ofReal D.L * ENNReal.ofReal (omissionProb D.μ D.q D.TP) := by
          rw [omissionProb, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
      _ = ENNReal.ofReal (D.L * omissionProb D.μ D.q D.TP) := (ENNReal.ofReal_mul hL).symm
  /-- Step 5. Combine and pass to real numbers. -/
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hL hom) (h1.trans_eq h2)

@[blueprint "thm:flat-neurips"
  (statement := /-- \emph{Setting 1 success guarantee.} Consider an imitation setting with
    average certificate length $L$, intrinsic search loss $\eta$ and imitation error $e(\pi)$,
    and assume the margin condition with constants $C,\beta>0$. Assume search completeness:
    the search fails only if some teacher action is omitted from the corresponding student
    top-$k$ list. Then, with $p=\beta/(\beta+2)$ and $c=c(C,\beta)$,
    \[
      1-\mathbb E_{s_0\sim q_{0\mid\mathcal E}}[V_T^\pi(s_0)]=\mathbb P(\text{failure})
        \le L\bigl(\eta+c\,e(\pi)^p\bigr).
    \] -/)]
theorem flat_success [IsProbabilityMeasure P] (D : ImitationSetting P S A) {Δ : S → ℝ}
    {C β : ℝ} (hmargin : MarginCond D.μ D.q D.TQ Δ C β) {fail : Set Ω}
    (hcomplete : fail ⊆ D.omitted) :
    P.real fail ≤ D.L * (D.η + cMargin C β * D.e ^ (β / (β + 2))) := by
  have := D.μ_prob
  /-- Step 1. By search completeness and the certificate omission bound,
  $\mathbb P(\text{failure})\le\mathbb P(\text{omitted})
  \le L\cdot\mathbb P_{\mathcal D}(A\notin T_k(\pi(\cdot\mid S)))$. -/
  have h1 : P.real fail ≤ D.L * omissionProb D.μ D.q D.TP :=
    (measureReal_mono hcomplete).trans D.measureReal_omitted_le
  /-- Step 2. By the top-$k$ omission bound under the margin condition,
  $\mathbb P_{\mathcal D}(A\notin T_k(\pi(\cdot\mid S)))\le\eta+c\,e(\pi)^p$. -/
  have h2 : omissionProb D.μ D.q D.TP ≤ D.η + cMargin C β * D.e ^ (β / (β + 2)) :=
    topk_omission_margin D.model D.TQ_topk D.TP_topk D.TQ_meas D.TP_meas hmargin
  /-- Step 3. Multiply by $L\ge 0$. -/
  exact h1.trans (mul_le_mul_of_nonneg_left h2 D.L_nonneg)

@[blueprint "thm:flat-nomargin"
  (statement := /-- \emph{Setting 1 without a margin condition.} In an imitation setting with
    search completeness, $\mathbb P(\text{failure})\le L\bigl(\eta+\sqrt{2e(\pi)}\bigr)$. -/)]
theorem flat_success_sqrt [IsProbabilityMeasure P] (D : ImitationSetting P S A)
    {fail : Set Ω} (hcomplete : fail ⊆ D.omitted) :
    P.real fail ≤ D.L * (D.η + Real.sqrt (2 * D.e)) := by
  have := D.μ_prob
  /-- Step 1. By search completeness and the certificate omission bound,
  $\mathbb P(\text{failure})\le\mathbb P(\text{omitted})
  \le L\cdot\mathbb P_{\mathcal D}(A\notin T_k(\pi(\cdot\mid S)))$. -/
  have h1 : P.real fail ≤ D.L * omissionProb D.μ D.q D.TP :=
    (measureReal_mono hcomplete).trans D.measureReal_omitted_le
  /-- Step 2. By the top-$k$ omission bound without a margin condition,
  $\mathbb P_{\mathcal D}(A\notin T_k(\pi(\cdot\mid S)))\le\eta+\sqrt{2e(\pi)}$. -/
  have h2 : omissionProb D.μ D.q D.TP ≤ D.η + Real.sqrt (2 * D.e) :=
    topk_omission_sqrt D.model D.TQ_topk D.TP_topk D.TQ_meas D.TP_meas
  /-- Step 3. Multiply by $L\ge 0$. -/
  exact h1.trans (mul_le_mul_of_nonneg_left h2 D.L_nonneg)

@[blueprint "thm:flat-sharp"
  (statement := /-- \emph{Setting 1 with the sharp exponent.} Under the margin condition and
    search completeness,
    $\mathbb P(\text{failure})\le L\bigl(\eta+c'(C,\beta)\,e(\pi)^{(\beta+1)/(\beta+2)}\bigr)$. -/)]
theorem flat_success_sharp [IsProbabilityMeasure P] (D : ImitationSetting P S A) {Δ : S → ℝ}
    {C β : ℝ} (hmargin : MarginCond D.μ D.q D.TQ Δ C β) {fail : Set Ω}
    (hcomplete : fail ⊆ D.omitted) :
    P.real fail ≤ D.L * (D.η + cMarginSharp C β * D.e ^ ((β + 1) / (β + 2))) := by
  have := D.μ_prob
  /-- Step 1. By search completeness and the certificate omission bound,
  $\mathbb P(\text{failure})\le\mathbb P(\text{omitted})
  \le L\cdot\mathbb P_{\mathcal D}(A\notin T_k(\pi(\cdot\mid S)))$. -/
  have h1 : P.real fail ≤ D.L * omissionProb D.μ D.q D.TP :=
    (measureReal_mono hcomplete).trans D.measureReal_omitted_le
  /-- Step 2. By the top-$k$ omission bound with the sharp exponent,
  $\mathbb P_{\mathcal D}(A\notin T_k(\pi(\cdot\mid S)))
  \le\eta+c'\,e(\pi)^{(\beta+1)/(\beta+2)}$. -/
  have h2 : omissionProb D.μ D.q D.TP
      ≤ D.η + cMarginSharp C β * D.e ^ ((β + 1) / (β + 2)) :=
    topk_omission_margin_sharp D.model D.TQ_topk D.TP_topk D.TQ_meas D.TP_meas hmargin
  /-- Step 3. Multiply by $L\ge 0$. -/
  exact h1.trans (mul_le_mul_of_nonneg_left h2 D.L_nonneg)

@[blueprint "thm:flat-logloss"
  (statement := /-- \emph{Setting 1 in terms of the log-loss.} In an imitation setting with
    search completeness and integrable teacher entropy,
    \[
      \mathbb P(\text{failure})\,\log(k+1)\le L\,R(\pi)=L\,(\bar H+e(\pi)),
    \]
    where $L\,R(\pi)=\mathbb E[-\log\pi(Y)]$ is the expected negative log-likelihood of the
    teacher certificate under the student. -/)]
theorem flat_success_logloss [IsProbabilityMeasure P] (D : ImitationSetting P S A)
    (hent : Integrable (fun s => entFin (D.q s)) D.μ) {fail : Set Ω}
    (hcomplete : fail ⊆ D.omitted) :
    P.real fail * Real.log ((D.k : ℝ) + 1) ≤ D.L * D.risk := by
  have := D.μ_prob
  /-- Step 1. By search completeness and the certificate omission bound,
  $\mathbb P(\text{failure})\le\mathbb P(\text{omitted})
  \le L\cdot\mathbb P_{\mathcal D}(A\notin T_k(\pi(\cdot\mid S)))$. -/
  have h1 : P.real fail ≤ D.L * omissionProb D.μ D.q D.TP :=
    (measureReal_mono hcomplete).trans D.measureReal_omitted_le
  /-- Step 2. By the top-$k$ omission bound from the log-loss,
  $\mathbb P_{\mathcal D}(A\notin T_k(\pi(\cdot\mid S)))\,\log(k+1)\le R(\pi)$. -/
  have h2 : omissionProb D.μ D.q D.TP * Real.log ((D.k : ℝ) + 1) ≤ D.risk :=
    (topk_omission_logloss D.model D.TP_topk D.TP_meas hent).1
  /-- Step 3. Multiply the first bound by $\log(k+1)\ge 0$ and the second by $L\ge 0$. -/
  have hk : (0 : ℝ) ≤ (D.k : ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log ((D.k : ℝ) + 1) := Real.log_nonneg (by linarith)
  calc P.real fail * Real.log ((D.k : ℝ) + 1)
      ≤ D.L * omissionProb D.μ D.q D.TP * Real.log ((D.k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right h1 hlog
    _ = D.L * (omissionProb D.μ D.q D.TP * Real.log ((D.k : ℝ) + 1)) := mul_assoc _ _ _
    _ ≤ D.L * D.risk := mul_le_mul_of_nonneg_left h2 D.L_nonneg

@[blueprint "lem:omitted-le-logloss"
  (statement := /-- In an imitation setting with list size $k\ge 1$ and integrable teacher
    entropy, the probability that some teacher decision is omitted from the student's
    top-$k$ lists is at most $L\,R(\pi)/\log(k+1)$. -/)]
theorem ImitationSetting.measureReal_omitted_le_risk_div [IsProbabilityMeasure P]
    (D : ImitationSetting P S A) (hk : 1 ≤ D.k)
    (hent : Integrable (fun s => entFin (D.q s)) D.μ) :
    P.real D.omitted ≤ D.L * D.risk / Real.log ((D.k : ℝ) + 1) := by
  /-- Since $k\ge 1$, $\log(k+1)>0$; divide the log-loss form of the Setting 1 bound,
  applied to the omission event itself, by $\log(k+1)$. -/
  have hk' : (1 : ℝ) ≤ (D.k : ℝ) := by exact_mod_cast hk
  have hlog : 0 < Real.log ((D.k : ℝ) + 1) := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlog]
  exact flat_success_logloss D hent Subset.rfl

end Flat

section Hier

variable {Shi Ahi Slo Alo : Type*} [MeasurableSpace Shi] [MeasurableSpace Ahi]
  [MeasurableSingletonClass Ahi] [Fintype Ahi] [DecidableEq Ahi] [MeasurableSpace Slo]
  [MeasurableSpace Alo] [MeasurableSingletonClass Alo] [Fintype Alo] [DecidableEq Alo]

@[blueprint "thm:hier-neurips"
  (statement := /-- \emph{Setting 2 success guarantee.} Let the high-level and the low-level
    decisions of a successful hierarchical certificate form two imitation settings, with
    average decision counts $L_{\mathrm{hi}},L_{\mathrm{lo}}$, and assume the margin
    condition for both. Let $\mathcal C_{\mathrm{graph}}$ be the graph-coverage event, with
    $\Delta_{\mathrm{graph}}=\mathbb P(\mathcal C_{\mathrm{graph}}^c)$. Assume hierarchical
    search completeness: the search fails only if the graph is not covered or some high- or
    low-level teacher action is omitted from the corresponding student top-$k$ list. Then
    \[
      \mathbb P(\text{failure})\le\Delta_{\mathrm{graph}}
        +L_{\mathrm{hi}}\bigl(\eta_{\mathrm{hi}}
          +c_{\mathrm{hi}}e_{\mathrm{hi}}(\pi_{\mathrm{hi}})^{p_{\mathrm{hi}}}\bigr)
        +L_{\mathrm{lo}}\bigl(\eta_{\mathrm{lo}}
          +c_{\mathrm{lo}}e_{\mathrm{lo}}(\pi_{\mathrm{lo}})^{p_{\mathrm{lo}}}\bigr),
    \]
    with $p_\tau=\beta_\tau/(\beta_\tau+2)$ and $c_\tau=c(C_\tau,\beta_\tau)$. -/)]
theorem hier_success [IsProbabilityMeasure P] (Dhi : ImitationSetting P Shi Ahi)
    (Dlo : ImitationSetting P Slo Alo) {Δhi : Shi → ℝ} {Chi βhi : ℝ}
    (hhi : MarginCond Dhi.μ Dhi.q Dhi.TQ Δhi Chi βhi) {Δlo : Slo → ℝ} {Clo βlo : ℝ}
    (hlo : MarginCond Dlo.μ Dlo.q Dlo.TQ Δlo Clo βlo) {cover fail : Set Ω}
    (hcomplete : fail ⊆ coverᶜ ∪ Dhi.omitted ∪ Dlo.omitted) :
    P.real fail ≤ P.real coverᶜ
      + Dhi.L * (Dhi.η + cMargin Chi βhi * Dhi.e ^ (βhi / (βhi + 2)))
      + Dlo.L * (Dlo.η + cMargin Clo βlo * Dlo.e ^ (βlo / (βlo + 2))) := by
  /-- Step 1. By hierarchical search completeness and the union bound,
  $\mathbb P(\text{failure})\le\mathbb P(\mathcal C_{\mathrm{graph}}^c)
  +\mathbb P(\text{omitted}_{\mathrm{hi}})+\mathbb P(\text{omitted}_{\mathrm{lo}})$. -/
  have h0 : P.real fail ≤ P.real coverᶜ + P.real Dhi.omitted + P.real Dlo.omitted :=
    calc P.real fail ≤ P.real (coverᶜ ∪ Dhi.omitted ∪ Dlo.omitted) :=
        measureReal_mono hcomplete
      _ ≤ P.real (coverᶜ ∪ Dhi.omitted) + P.real Dlo.omitted := measureReal_union_le _ _
      _ ≤ P.real coverᶜ + P.real Dhi.omitted + P.real Dlo.omitted :=
        add_le_add (measureReal_union_le _ _) le_rfl
  /-- Step 2. The Setting 1 guarantee applied to the high-level decisions, with the omission
  event as the failure event. -/
  have h1 : P.real Dhi.omitted
      ≤ Dhi.L * (Dhi.η + cMargin Chi βhi * Dhi.e ^ (βhi / (βhi + 2))) :=
    flat_success Dhi hhi Subset.rfl
  /-- Step 3. The same for the low-level decisions. -/
  have h2 : P.real Dlo.omitted
      ≤ Dlo.L * (Dlo.η + cMargin Clo βlo * Dlo.e ^ (βlo / (βlo + 2))) :=
    flat_success Dlo hlo Subset.rfl
  linarith

@[blueprint "thm:hier-logloss"
  (statement := /-- \emph{Setting 2 in terms of the log-loss, with the graph as a decision.}
    Treat the choice of the proof graph as a third imitation setting with one decision per
    certificate ($L_{\mathcal M}=1$). If the search fails only if some graph, high-level or
    low-level teacher decision is omitted from the corresponding student top-$k$ list, then
    \[
      \mathbb P(\text{failure})\le\frac{R_{\mathcal M}(g)}{\log(k_{\mathcal M}+1)}
        +\frac{L_{\mathrm{hi}}R_{\mathrm{hi}}(\pi_{\mathrm{hi}})}{\log(k_{\mathrm{hi}}+1)}
        +\frac{L_{\mathrm{lo}}R_{\mathrm{lo}}(\pi_{\mathrm{lo}})}{\log(k_{\mathrm{lo}}+1)},
    \]
    provided the three list sizes are at least $1$ and the teacher entropies are integrable.
    The graph predictor is priced by its own log-loss; no separate coverage-conversion
    assumption is needed. -/)]
theorem hier_success_logloss [IsProbabilityMeasure P] {Sg Ag : Type*} [MeasurableSpace Sg]
    [MeasurableSpace Ag] [MeasurableSingletonClass Ag] [Fintype Ag] [DecidableEq Ag]
    (Dg : ImitationSetting P Sg Ag) (Dhi : ImitationSetting P Shi Ahi)
    (Dlo : ImitationSetting P Slo Alo) (hLg : Dg.L = 1) (hkg : 1 ≤ Dg.k) (hkhi : 1 ≤ Dhi.k)
    (hklo : 1 ≤ Dlo.k) (hentg : Integrable (fun s => entFin (Dg.q s)) Dg.μ)
    (henthi : Integrable (fun s => entFin (Dhi.q s)) Dhi.μ)
    (hentlo : Integrable (fun s => entFin (Dlo.q s)) Dlo.μ) {fail : Set Ω}
    (hcomplete : fail ⊆ Dg.omitted ∪ Dhi.omitted ∪ Dlo.omitted) :
    P.real fail ≤ Dg.risk / Real.log ((Dg.k : ℝ) + 1)
      + Dhi.L * Dhi.risk / Real.log ((Dhi.k : ℝ) + 1)
      + Dlo.L * Dlo.risk / Real.log ((Dlo.k : ℝ) + 1) := by
  /-- Step 1. By search completeness and the union bound,
  $\mathbb P(\text{failure})\le\mathbb P(\text{omitted}_{\mathcal M})
  +\mathbb P(\text{omitted}_{\mathrm{hi}})+\mathbb P(\text{omitted}_{\mathrm{lo}})$. -/
  have h0 : P.real fail ≤ P.real Dg.omitted + P.real Dhi.omitted + P.real Dlo.omitted :=
    calc P.real fail ≤ P.real (Dg.omitted ∪ Dhi.omitted ∪ Dlo.omitted) :=
        measureReal_mono hcomplete
      _ ≤ P.real (Dg.omitted ∪ Dhi.omitted) + P.real Dlo.omitted := measureReal_union_le _ _
      _ ≤ P.real Dg.omitted + P.real Dhi.omitted + P.real Dlo.omitted :=
        add_le_add (measureReal_union_le _ _) le_rfl
  /-- Step 2. For each of the three decision types, the log-loss form of the Setting 1
  bound gives $\mathbb P(\text{omitted}_\tau)\le L_\tau R_\tau/\log(k_\tau+1)$; for the
  graph, $L_{\mathcal M}=1$. -/
  have hg : P.real Dg.omitted ≤ Dg.risk / Real.log ((Dg.k : ℝ) + 1) := by
    have h := Dg.measureReal_omitted_le_risk_div hkg hentg
    rwa [hLg, one_mul] at h
  have hhi : P.real Dhi.omitted ≤ Dhi.L * Dhi.risk / Real.log ((Dhi.k : ℝ) + 1) :=
    Dhi.measureReal_omitted_le_risk_div hkhi henthi
  have hlo : P.real Dlo.omitted ≤ Dlo.L * Dlo.risk / Real.log ((Dlo.k : ℝ) + 1) :=
    Dlo.measureReal_omitted_le_risk_div hklo hentlo
  linarith

end Hier

section Unconditional

@[blueprint "thm:unconditional"
  (statement := /-- \emph{Unconditioned initial distribution.} Let $\mathbb P^0$ be the base
    law, $\mathcal E$ the event that the teacher succeeds, with
    $\alpha=\mathbb P^0(\mathcal E)>0$, and $\mathbb P=\mathbb P^0(\cdot\mid\mathcal E)$. If
    $\mathbb P(\text{failure})\le\varepsilon$ then the unconditional success probability is at
    least $\alpha(1-\varepsilon)$:
    $\mathbb P^0(\text{failure}^c)\ge\alpha\,(1-\varepsilon)$. -/)]
theorem success_unconditional {P0 : Measure Ω} [IsProbabilityMeasure P0] {E fail : Set Ω}
    (hE : MeasurableSet E) (hfail : MeasurableSet fail) {ε : ℝ}
    (h : (ProbabilityTheory.cond P0 E).real fail ≤ ε) :
    P0.real E * (1 - ε) ≤ P0.real failᶜ := by
  /-- Step 1. By the definition of the conditional probability,
  $\mathbb P(\text{failure})\,\mathbb P^0(\mathcal E)
  =\mathbb P^0(\mathcal E\cap\text{failure})$. -/
  have hmul : (ProbabilityTheory.cond P0 E).real fail * P0.real E = P0.real (E ∩ fail) := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_mul, ProbabilityTheory.cond_mul_eq_inter hE fail P0]
  have hE0 : 0 ≤ P0.real E := measureReal_nonneg
  have h3 : P0.real (E ∩ fail) ≤ ε * P0.real E := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right h hE0
  /-- Step 2. $\mathbb P^0(\mathcal E\cap\text{failure})
  +\mathbb P^0(\mathcal E\setminus\text{failure})=\mathbb P^0(\mathcal E)$ and
  $\mathcal E\setminus\text{failure}\subseteq\text{failure}^c$. -/
  have hsplit : P0.real (E ∩ fail) + P0.real (E \ fail) = P0.real E :=
    measureReal_inter_add_sdiff hfail
  have hsub : P0.real (E \ fail) ≤ P0.real failᶜ := measureReal_mono fun _ hω => hω.2
  /-- Step 3. Hence $\mathbb P^0(\text{failure}^c)\ge\mathbb P^0(\mathcal E)
  -\varepsilon\,\mathbb P^0(\mathcal E)$. -/
  calc P0.real E * (1 - ε) = P0.real E - ε * P0.real E := by ring
    _ ≤ P0.real (E \ fail) := by linarith
    _ ≤ P0.real failᶜ := hsub

@[blueprint "thm:fallback"
  (statement := /-- \emph{A prover with a fallback is never worse.} If a combined prover fails
    only when both of two provers fail (for example a hierarchical prover that falls back to
    flat search, each run with half of the budget), then its failure probability is at most
    the smaller of the two failure probabilities. In particular a wrong proof graph cannot
    make it worse than the flat prover at half the budget. -/)]
theorem fallback_fail_le {fail fail₁ fail₂ : Set Ω} [IsFiniteMeasure P]
    (h : fail ⊆ fail₁ ∩ fail₂) : P.real fail ≤ min (P.real fail₁) (P.real fail₂) := by
  /-- The failure event is contained in each of the two failure events; use monotonicity of
  $\mathbb P$ twice. -/
  exact le_min (measureReal_mono (h.trans Set.inter_subset_left))
    (measureReal_mono (h.trans Set.inter_subset_right))

end Unconditional

section SmallK

variable {S A : Type*} [MeasurableSpace S] [Fintype A] [DecidableEq A]

@[blueprint "prop:teacher-concentration"
  (statement := /-- \emph{Teacher concentration implies small $k$.} If the teacher top-$k_0$
    mass loss satisfies $\eta_{k_0}(s)\le\varepsilon$ outside a set of states of probability
    at most $\zeta$, then $\mathbb E[\eta_{k_0}(S)]\le\varepsilon+\zeta$. -/)]
theorem omissionProb_le_of_concentrated {μ : Measure S} [IsProbabilityMeasure μ]
    {q : S → A → ℝ} (hq : ∀ s, IsPMF (q s)) (hqm : ∀ a, Measurable fun s => q s a)
    {TQ : S → Finset A} (hTQm : MeasurableList TQ) {ε ζ : ℝ} (hε : 0 ≤ ε)
    (h : μ.real {s | ε < massOutside (q s) (TQ s)} ≤ ζ) :
    omissionProb μ q TQ ≤ ε + ζ := by
  /-- Step 1. The function $\eta_{k_0}$ is measurable with values in $[0,1]$, hence
  integrable, and the exceptional set $B=\{\eta_{k_0}>\varepsilon\}$ is measurable. -/
  have hmeas : Measurable fun s => massOutside (q s) (TQ s) := hTQm.measurable_massOutside hqm
  have hint : Integrable (fun s => massOutside (q s) (TQ s)) μ :=
    hTQm.integrable_massOutside hq hqm
  have hB : MeasurableSet {s | ε < massOutside (q s) (TQ s)} :=
    measurableSet_lt measurable_const hmeas
  have hind : Integrable
      ({s | ε < massOutside (q s) (TQ s)}.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator hB
  /-- Step 2. Pointwise, $\eta_{k_0}(s)\le\varepsilon+\mathbf 1_B(s)$: on $B$ because
  $\eta_{k_0}\le 1$ and $\varepsilon\ge 0$, outside $B$ by the definition of $B$. -/
  have hpt : ∀ s, massOutside (q s) (TQ s)
      ≤ ε + {s | ε < massOutside (q s) (TQ s)}.indicator (fun _ => (1 : ℝ)) s := by
    intro s
    by_cases hs : ε < massOutside (q s) (TQ s)
    · rw [Set.indicator_of_mem (show s ∈ {s | ε < massOutside (q s) (TQ s)} from hs)]
      linarith [(massOutside_mem_Icc (hq s) (TQ s)).2]
    · rw [Set.indicator_of_notMem (show s ∉ {s | ε < massOutside (q s) (TQ s)} from hs)]
      linarith [not_lt.mp hs]
  /-- Step 3. Integrate: $\mathbb E[\eta_{k_0}(S)]\le\varepsilon+\mu(B)
  \le\varepsilon+\zeta$. -/
  calc omissionProb μ q TQ = ∫ s, massOutside (q s) (TQ s) ∂μ := rfl
    _ ≤ ∫ s, (ε
          + {s | ε < massOutside (q s) (TQ s)}.indicator (fun _ => (1 : ℝ)) s) ∂μ :=
        integral_mono hint ((integrable_const ε).add hind) hpt
    _ = ε + μ.real {s | ε < massOutside (q s) (TQ s)} := by
        rw [integral_add (integrable_const ε) hind, integral_const,
          integral_indicator_const 1 hB]
        simp
    _ ≤ ε + ζ := by linarith

@[blueprint "prop:pretraining-small-k"
  (statement := /-- \emph{Pretraining can make a small $k$ usable.} If
    $\eta\le\varepsilon_{\mathrm{bias}}$ and
    $e(\pi)\le(\varepsilon_{\mathrm{learn}}/c)^{1/p}$ with $c>0$, $p>0$, then the one-step
    failure term satisfies
    $\eta+c\,e(\pi)^p\le\varepsilon_{\mathrm{bias}}+\varepsilon_{\mathrm{learn}}$. -/)]
theorem one_step_term_le {η e c p εbias εlearn : ℝ} (hc : 0 < c) (hp : 0 < p) (he0 : 0 ≤ e)
    (hεl : 0 ≤ εlearn) (hη : η ≤ εbias) (he : e ≤ (εlearn / c) ^ (1 / p)) :
    η + c * e ^ p ≤ εbias + εlearn := by
  /-- Step 1. Raising $e(\pi)\le(\varepsilon_{\mathrm{learn}}/c)^{1/p}$ to the power $p>0$
  gives $e(\pi)^p\le\varepsilon_{\mathrm{learn}}/c$. -/
  have h1 : e ^ p ≤ εlearn / c := by
    calc e ^ p ≤ ((εlearn / c) ^ (1 / p)) ^ p := Real.rpow_le_rpow he0 he hp.le
      _ = (εlearn / c) ^ (1 / p * p) := (Real.rpow_mul (div_nonneg hεl hc.le) _ _).symm
      _ = εlearn / c := by rw [one_div_mul_cancel hp.ne', Real.rpow_one]
  /-- Step 2. Multiply by $c>0$ and add $\eta\le\varepsilon_{\mathrm{bias}}$. -/
  have h2 : c * e ^ p ≤ εlearn := by
    calc c * e ^ p ≤ c * (εlearn / c) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = εlearn := by field_simp
  linarith

end SmallK

end LeanStatProve.Hier
