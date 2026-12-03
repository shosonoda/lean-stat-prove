import LeanStatProve.Hier.Setting.Context
import LeanStatProve.ToMathlib.IIDCover

/-!
# The minimal model: finite realizable classes of certificate predictors

Test theorems are drawn from a probability space `(Ω, P)`; training uses `N` independent
theorems. A predictor `h` of a finite class `H` has a set `bad h` of theorems on whose
teacher certificate it omits some required action. The learner returns any predictor that
is *consistent* with the training theorems (no omission on any of them).

* `pac_consistent`: the realizable PAC bound for the event that a consistent predictor has
  `P (bad h) > t`.
* `certificate_direct`: with probability at least `1 - α` every consistent predictor fails
  with probability at most `log (|H| / α) / N` — independently of the certificate length.
* `certificate_via_rate`: the route of the minimal model (per-decision omission rate times
  certificate length) gives `ℓ * log (|H| / α) / N`.

So in the minimal model the factor `ℓ` in the sufficient-sample threshold, and with it the
exponential ratio of the flat and hierarchical thresholds, is produced by the analysis: the
direct bound gives the same threshold `log (|H| / α) / δ` for both representations.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LeanStatProve.Hier

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Type*} [Fintype H]

-- The hypothesis `ht : 0 ≤ t` of the paper's statement is not needed: the bound holds for
-- every real `t`.
set_option linter.unusedVariables false in
@[blueprint "thm:pac-consistent"
  (statement := /-- \emph{Realizable PAC bound.} Let $\mathrm{bad}(h)\subseteq\Omega$ be
    measurable for each $h$ in a finite class $H$, and let $\omega_1,\dots,\omega_N$ be
    independent with law $\mathbb P$. For every $t\ge 0$,
    \[
      \mathbb P^{\otimes N}\bigl(\exists h\in H:\ \omega_n\notin\mathrm{bad}(h)\ \forall n
        \ \text{and}\ \mathbb P(\mathrm{bad}(h))>t\bigr)\le|H|\,(1-t)^N\le|H|\,e^{-Nt} .
    \] -/)]
theorem pac_consistent [IsProbabilityMeasure P] (bad : H → Set Ω)
    (hbad : ∀ h, MeasurableSet (bad h)) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ h, (∀ n, ω n ∉ bad h) ∧ t < P.real (bad h)}
      ≤ Fintype.card H * Real.exp (-(N * t)) := by
  /-- Step 1 (one predictor). Fix $h$. If $\mathbb P(\mathrm{bad}(h))>t$, the event that
  no training theorem lies in $\mathrm{bad}(h)$ is a cylinder of probability
  $(1-\mathbb P(\mathrm{bad}(h)))^N\le(1-t)^N\le e^{-Nt}$, by independence and
  $1-t\le e^{-t}$. If $\mathbb P(\mathrm{bad}(h))\le t$, the event
  ``$h$ is consistent and $\mathbb P(\mathrm{bad}(h))>t$'' is empty. -/
  have hterm : ∀ h, (Measure.pi fun _ : Fin N => P)
      {ω : Fin N → Ω | (∀ n, ω n ∉ bad h) ∧ t < P.real (bad h)}
        ≤ ENNReal.ofReal (Real.exp (-(N * t))) := by
    intro h
    by_cases hth : t < P.real (bad h)
    · have h1 := pi_forall_notMem_le_exp (ι := Fin N) P (hbad h)
        (ENNReal.ofReal_le_of_le_toReal hth.le)
      rw [Fintype.card_fin] at h1
      exact (measure_mono fun ω hω => hω.1).trans h1
    · have hempty : {ω : Fin N → Ω | (∀ n, ω n ∉ bad h) ∧ t < P.real (bad h)} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => hth hω.2
      rw [hempty, measure_empty]
      exact zero_le
  /-- Step 2 (union bound). The event of the theorem is the union over $h\in H$ of the
  events of Step 1, so its probability is at most $|H|\,e^{-Nt}$. -/
  have hunion : {ω : Fin N → Ω | ∃ h, (∀ n, ω n ∉ bad h) ∧ t < P.real (bad h)}
      = ⋃ h, {ω : Fin N → Ω | (∀ n, ω n ∉ bad h) ∧ t < P.real (bad h)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
  have hE : (Measure.pi fun _ : Fin N => P)
      {ω : Fin N → Ω | ∃ h, (∀ n, ω n ∉ bad h) ∧ t < P.real (bad h)}
        ≤ ENNReal.ofReal (Fintype.card H * Real.exp (-(N * t))) := by
    rw [hunion]
    calc (Measure.pi fun _ : Fin N => P)
          (⋃ h, {ω : Fin N → Ω | (∀ n, ω n ∉ bad h) ∧ t < P.real (bad h)})
        ≤ ∑ h, (Measure.pi fun _ : Fin N => P)
            {ω : Fin N → Ω | (∀ n, ω n ∉ bad h) ∧ t < P.real (bad h)} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _h : H, ENNReal.ofReal (Real.exp (-(N * t))) :=
          Finset.sum_le_sum fun h _ => hterm h
      _ = ENNReal.ofReal (Fintype.card H * Real.exp (-(N * t))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hE

@[blueprint "thm:certificate-direct"
  (statement := /-- \emph{Direct sufficient-sample certificate.} Let $0<\alpha$, $N\ge 1$ and
    $H$ nonempty. With probability at least $1-\alpha$ over the training theorems, every
    predictor $h$ that is consistent with them satisfies
    \[
      \mathbb P(\mathrm{bad}(h))\le\frac{\log(|H|/\alpha)}{N} .
    \]
    If the search with $h$ fails only on $\mathrm{bad}(h)$ (certificate recovery), the
    failure probability is at most $\log(|H|/\alpha)/N$, so
    $N\ge\log(|H|/\alpha)/\delta$ training theorems suffice for failure at most $\delta$,
    whatever the length of the certificates. -/)]
theorem certificate_direct [IsProbabilityMeasure P] [Nonempty H] (bad : H → Set Ω)
    (hbad : ∀ h, MeasurableSet (bad h)) {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ h, (∀ n, ω n ∉ bad h) ∧
          Real.log (Fintype.card H / α) / N < P.real (bad h)}
      ≤ α := by
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rcases lt_or_ge (Real.log (Fintype.card H / α) / N) 0 with hneg | hnonneg
  · /-- Step 1 (trivial case). Let $t:=\log(|H|/\alpha)/N$. If $t<0$ then
    $|H|/\alpha<1$, i.e.\ $\alpha>|H|\ge 1$, and the bound holds because a probability
    is at most $1$. -/
    have hlog : Real.log (Fintype.card H / α) < 0 := by
      rwa [div_lt_iff₀ hNr, zero_mul] at hneg
    have h1 : (Fintype.card H : ℝ) / α < 1 := (Real.log_neg_iff (div_pos hcard hα)).1 hlog
    have h2 : (Fintype.card H : ℝ) < α := (div_lt_one hα).1 h1
    have h3 : (1 : ℝ) ≤ Fintype.card H := Nat.one_le_cast.2 Fintype.card_pos
    exact measureReal_le_one.trans (by linarith)
  · /-- Step 2 (main case). If $t\ge 0$, the realizable PAC bound at $t$ gives the bound
    $|H|\,e^{-Nt}=|H|\cdot\alpha/|H|=\alpha$. -/
    have h := pac_consistent (P := P) bad hbad N hnonneg
    have hexp : Real.exp (-(N * (Real.log (Fintype.card H / α) / N)))
        = α / Fintype.card H := by
      rw [mul_div_cancel₀ _ hNr.ne', Real.exp_neg, Real.exp_log (div_pos hcard hα), inv_div]
    rw [hexp, mul_div_cancel₀ _ hcard.ne'] at h
    exact h

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace DecisionProcess

@[blueprint "lem:occ-eq-tsum"
  (statement := /-- For a measurable decision process and a measurable set $E$ of decisions,
    the occurrence measure is the sum of the probabilities of the events ``the $i$-th
    decision exists and lies in $E$'':
    $\nu(E)=\sum_{i\ge 0}\mathbb P\bigl((S_i,A_i)\in E,\ i<L\bigr)$. -/)]
theorem occ_eq_tsum_measure_inter (Y : DecisionProcess Ω S A) (hY : Y.IsMeasurable)
    (P : Measure Ω) {E : Set (S × A)} (hE : MeasurableSet E) :
    Y.occ P E = ∑' i : ℕ, P (Y.dec i ⁻¹' E ∩ {ω | i < Y.len ω}) := by
  rw [occ, Measure.sum_apply _ hE]
  refine tsum_congr fun i => ?_
  rw [Measure.map_apply (hY.dec i) hE, Measure.restrict_apply (hY.dec i hE)]

omit [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A] in
@[blueprint "lem:omitted-eq-iunion"
  (statement := /-- The omission event is the countable union of the events ``the $i$-th
    decision exists and is omitted'':
    $\{\exists i<L:\ A_i\notin K(S_i)\}
      =\bigcup_{i\ge 0}\{A_i\notin K(S_i),\ i<L\}$. -/)]
theorem omitted_eq_iUnion_inter (Y : DecisionProcess Ω S A) (K : S → Set A) :
    Y.omitted K = ⋃ i : ℕ, Y.dec i ⁻¹' {z | z.2 ∉ K z.1} ∩ {ω | i < Y.len ω} := by
  ext ω
  simp only [omitted, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, h, hi⟩, fun ⟨i, h, hi⟩ => ⟨i, hi, h⟩⟩

@[blueprint "lem:omitted-measurable"
  (statement := /-- For a measurable decision process and lists $K(s)$ such that
    $\{(s,a):a\notin K(s)\}$ is measurable, the omission event
    $\{\exists i<L:\ A_i\notin K(S_i)\}$ is measurable. -/)]
theorem IsMeasurable.measurableSet_omitted {Y : DecisionProcess Ω S A} (hY : Y.IsMeasurable)
    {K : S → Set A} (hK : MeasurableSet {z : S × A | z.2 ∉ K z.1}) :
    MeasurableSet (Y.omitted K) := by
  rw [omitted_eq_iUnion_inter]
  exact MeasurableSet.iUnion fun i => (hY.dec i hK).inter (hY.len measurableSet_Ioi)

end DecisionProcess

@[blueprint "lem:omission-rate-le"
  (statement := /-- If every certificate has the same length $\ell\ge 1$, the per-decision
    omission rate $\varepsilon=\mathbb E[O]/\ell$ of a predictor is at most the probability
    that the certificate contains an omission: $O/\ell\le\mathbf 1\{O\ge 1\}$. Conversely the
    probability of an omission is at most $\ell\,\varepsilon$ (the certificate omission
    bound). -/)]
theorem omission_rate_le_measure_omitted [IsProbabilityMeasure P] (Y : DecisionProcess Ω S A)
    (hY : Y.IsMeasurable) {K : S → Set A} (hK : MeasurableSet {z : S × A | z.2 ∉ K z.1})
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hlen : ∀ ω, Y.len ω = ℓ) :
    (Y.occ P {z | z.2 ∉ K z.1}).toReal / ℓ ≤ P.real (Y.omitted K) ∧
      P.real (Y.omitted K) ≤ ℓ * ((Y.occ P {z | z.2 ∉ K z.1}).toReal / ℓ) := by
  have hℓr : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  /-- Step 1. Let $E=\{(s,a):a\notin K(s)\}$ and $T_i=\{(S_i,A_i)\in E,\ i<L\}$. Then
  $\nu(E)=\sum_i\mathbb P(T_i)$, and $T_i=\emptyset$ for $i\ge\ell$ because $L\equiv\ell$,
  so $\nu(E)=\sum_{i<\ell}\mathbb P(T_i)$. -/
  have hocc : Y.occ P {z | z.2 ∉ K z.1}
      = ∑ i ∈ Finset.range ℓ, P (Y.dec i ⁻¹' {z | z.2 ∉ K z.1} ∩ {ω | i < Y.len ω}) := by
    rw [Y.occ_eq_tsum_measure_inter hY P hK]
    refine tsum_eq_sum fun i hi => ?_
    have hempty : Y.dec i ⁻¹' {z | z.2 ∉ K z.1} ∩ {ω | i < Y.len ω} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => hi (Finset.mem_range.2 ?_)
      have h1 : i < Y.len ω := hω.2
      rwa [hlen ω] at h1
    rw [hempty, measure_empty]
  /-- Step 2. Each $T_i$ is contained in the omission event $\{O\ge 1\}$, hence
  $\nu(E)\le\ell\,\mathbb P(O\ge 1)<\infty$. -/
  have hle : Y.occ P {z | z.2 ∉ K z.1} ≤ ℓ * P (Y.omitted K) := by
    rw [hocc]
    calc ∑ i ∈ Finset.range ℓ, P (Y.dec i ⁻¹' {z | z.2 ∉ K z.1} ∩ {ω | i < Y.len ω})
        ≤ ∑ _i ∈ Finset.range ℓ, P (Y.omitted K) :=
          Finset.sum_le_sum fun i _ => measure_mono fun ω hω => ⟨i, hω.2, hω.1⟩
      _ = ℓ * P (Y.omitted K) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfin' : (ℓ : ℝ≥0∞) * P (Y.omitted K) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top ℓ) (measure_ne_top P _)
  have hfin : Y.occ P {z | z.2 ∉ K z.1} ≠ ∞ := ne_top_of_le_ne_top hfin' hle
  /-- Step 3. The omission event is the union of the $T_i$, hence by countable
  subadditivity $\mathbb P(O\ge 1)\le\sum_i\mathbb P(T_i)=\nu(E)$. -/
  have hge : P (Y.omitted K) ≤ Y.occ P {z | z.2 ∉ K z.1} := by
    rw [Y.occ_eq_tsum_measure_inter hY P hK, Y.omitted_eq_iUnion_inter K]
    exact measure_iUnion_le _
  /-- Step 4. Passing to real numbers and dividing by $\ell>0$ gives
  $\nu(E)/\ell\le\mathbb P(O\ge 1)\le\nu(E)=\ell\cdot(\nu(E)/\ell)$. -/
  constructor
  · have h1 := ENNReal.toReal_mono hfin' hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    rw [div_le_iff₀ hℓr, mul_comm]
    exact h1
  · rw [mul_div_cancel₀ _ hℓr.ne']
    exact ENNReal.toReal_mono hfin hge

@[blueprint "thm:certificate-via-rate"
  (statement := /-- \emph{The certificate of the minimal model} (omission learning curve and
    success certificate). Let every certificate have length $\ell\ge 1$ and let the
    predictors $h\in H$ have lists $K_h$. With probability at least $1-\alpha$ over the
    training theorems, every predictor $h$ without omissions on the training certificates
    has per-decision omission rate
    $\varepsilon(h)\le\log(|H|/\alpha)/N$, and therefore
    $\mathbb P(\text{omission})\le\ell\,\varepsilon(h)\le\ell\log(|H|/\alpha)/N$.
    The threshold $\ell\log(|H|/\alpha)/\delta$ obtained in this way exceeds the direct
    threshold $\log(|H|/\alpha)/\delta$ by the factor $\ell$. -/)]
theorem certificate_via_rate [IsProbabilityMeasure P] [Nonempty H]
    (Y : DecisionProcess Ω S A) (hY : Y.IsMeasurable) (K : H → S → Set A)
    (hK : ∀ h, MeasurableSet {z : S × A | z.2 ∉ K h z.1}) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hlen : ∀ ω, Y.len ω = ℓ) {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ h, (∀ n, ω n ∉ Y.omitted (K h)) ∧
          Real.log (Fintype.card H / α) / N
            < (Y.occ P {z | z.2 ∉ K h z.1}).toReal / ℓ}
      ≤ α := by
  /-- Step 1. The omission events $\mathrm{bad}(h)=\{\exists i<L:\ A_i\notin K_h(S_i)\}$
  are measurable. -/
  have hbad : ∀ h, MeasurableSet (Y.omitted (K h)) := fun h => hY.measurableSet_omitted (hK h)
  /-- Step 2. Since $\varepsilon(h)=\nu(E_h)/\ell\le\mathbb P(\mathrm{bad}(h))$, the event
  of the theorem is contained in the event that some predictor consistent with the training
  theorems has $\mathbb P(\mathrm{bad}(h))>\log(|H|/\alpha)/N$. -/
  have hsub : {ω : Fin N → Ω | ∃ h, (∀ n, ω n ∉ Y.omitted (K h)) ∧
        Real.log (Fintype.card H / α) / N
          < (Y.occ P {z | z.2 ∉ K h z.1}).toReal / ℓ} ⊆
      {ω : Fin N → Ω | ∃ h, (∀ n, ω n ∉ Y.omitted (K h)) ∧
        Real.log (Fintype.card H / α) / N < P.real (Y.omitted (K h))} := by
    rintro ω ⟨h, hω, hlt⟩
    exact ⟨h, hω, hlt.trans_le (omission_rate_le_measure_omitted Y hY (hK h) hℓ hlen).1⟩
  /-- Step 3. Conclude by monotonicity and the direct certificate. -/
  exact (measureReal_mono hsub).trans
    (certificate_direct (P := P) (fun h => Y.omitted (K h)) hbad hN hα)

end LeanStatProve.Hier
