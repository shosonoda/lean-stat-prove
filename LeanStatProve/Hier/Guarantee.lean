import LeanStatProve.Hier.SampleCount
import LeanStatProve.Hier.Success

/-!
# One guarantee for flat and hierarchical provers, and the ratio of the certified numbers

A success guarantee counts the decisions of a prover, weighted with the difficulty of each kind.

* `guarantee_kinds`: a prover whose decisions have finitely many kinds fails with probability
  at most `∑ τ, L τ * ω τ ≤ ∑ τ, L τ * R τ / log (k τ + 1)`. One kind is the flat prover
  (`flat_success_logloss`), three kinds are the hierarchical one (`hier_success_logloss`).
* `certified_number`: the number of training proofs that the guarantee certifies.
* `certified_ratio`: the ratio of the certified numbers of the two provers, the predictor of
  the proof graph included.
-/

open MeasureTheory Set

namespace LeanStatProve.Hier

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

@[blueprint "thm:guarantee-kinds"
  (statement := /-- \emph{Success guarantee.} Let the decisions of the teacher's proofs have
    finitely many kinds $\tau$, let the student try the $k_\tau\ge1$ most probable actions at a
    decision of kind $\tau$, and suppose that the search fails only if some decision of the
    teacher is not tried. Then
    \[
      \mathbb P(\text{failure})\le\sum_\tau L_\tau\,\omega_\tau
        \le\sum_\tau\frac{L_\tau R_\tau}{\log(k_\tau+1)} .
    \] -/)]
theorem guarantee_kinds [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {S A : ι → Type*}
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (D : ∀ i, ImitationSetting P (S i) (A i)) (hk : ∀ i, 1 ≤ (D i).k)
    (hent : ∀ i, Integrable (fun s => entFin ((D i).q s)) (D i).μ) {fail : Set Ω}
    (hcomplete : fail ⊆ ⋃ i, (D i).omitted) :
    P.real fail ≤ ∑ i, (D i).L * omissionProb (D i).μ (D i).q (D i).TP ∧
      ∑ i, (D i).L * omissionProb (D i).μ (D i).q (D i).TP
        ≤ ∑ i, (D i).L * (D i).risk / Real.log (((D i).k : ℝ) + 1) := by
  constructor
  · calc P.real fail ≤ P.real (⋃ i, (D i).omitted) := measureReal_mono hcomplete
      _ ≤ ∑ i, P.real (D i).omitted := measureReal_iUnion_fintype_le _
      _ ≤ _ := Finset.sum_le_sum fun i _ => (D i).measureReal_omitted_le
  · refine Finset.sum_le_sum fun i _ => ?_
    have := (D i).μ_prob
    have hk' : (1 : ℝ) ≤ ((D i).k : ℝ) := by exact_mod_cast hk i
    have hlog : 0 < Real.log (((D i).k : ℝ) + 1) := Real.log_pos (by linarith)
    rw [le_div_iff₀ hlog, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (topk_omission_logloss (D i).model (D i).TP_topk (D i).TP_meas (hent i)).1 (D i).L_nonneg

@[blueprint "def:certified-term"
  (statement := /-- The number of training proofs at which a kind of decisions with learning
    curve $\omega\le aN^{-\kappa}$ and mean number $L$ contributes at most $\delta/w$ to the
    guarantee: $(w\,a\,L/\delta)^{1/\kappa}$. -/)]
noncomputable def certifiedTerm (w a L κ δ : ℝ) : ℝ := (w * a * L / δ) ^ (1 / κ)

@[blueprint "thm:certified-number"
  (statement := /-- If $\omega_\tau\le a_\tau N^{-\kappa}$ for each of $w$ kinds of decisions and
    $N\ge\max_\tau(w\,a_\tau L_\tau/\delta)^{1/\kappa}$, then
    $\sum_\tau L_\tau\omega_\tau\le\delta$. -/)]
theorem certified_number {ι : Type*} [Fintype ι] [Nonempty ι] {L ω a : ι → ℝ} {κ δ N : ℝ}
    (hL : ∀ i, 0 < L i) (ha : ∀ i, 0 < a i) (hκ : 0 < κ) (hδ : 0 < δ)
    (hω : ∀ i, ω i ≤ a i * N ^ (-κ))
    (hN : ∀ i, certifiedTerm (Fintype.card ι) (a i) (L i) κ δ ≤ N) :
    ∑ i, L i * ω i ≤ δ := by
  have hw : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hterm : ∀ i, L i * ω i ≤ δ / Fintype.card ι := by
    intro i
    have hx : 0 < Fintype.card ι * a i * L i / δ :=
      div_pos (mul_pos (mul_pos hw (ha i)) (hL i)) hδ
    have hNi := hN i
    unfold certifiedTerm at hNi
    have hN0 : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) hNi
    have hpow : Fintype.card ι * a i * L i / δ ≤ N ^ κ := by
      calc Fintype.card ι * a i * L i / δ
          = ((Fintype.card ι * a i * L i / δ) ^ (1 / κ)) ^ κ := by
            rw [← Real.rpow_mul hx.le, one_div, inv_mul_cancel₀ hκ.ne', Real.rpow_one]
        _ ≤ N ^ κ := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hNi hκ.le
    have hNκ : 0 < N ^ κ := Real.rpow_pos_of_pos hN0 κ
    calc L i * ω i ≤ L i * (a i * N ^ (-κ)) := mul_le_mul_of_nonneg_left (hω i) (hL i).le
      _ = a i * L i / N ^ κ := by rw [Real.rpow_neg hN0.le]; ring
      _ ≤ δ / Fintype.card ι := by
          rw [div_le_div_iff₀ hNκ hw]
          rw [div_le_iff₀ hδ] at hpow
          linarith
  calc ∑ i, L i * ω i ≤ ∑ _i : ι, δ / Fintype.card ι := Finset.sum_le_sum fun i _ => hterm i
    _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

@[blueprint "thm:certified-ratio"
  (statement := /-- \emph{Ratio of the certified numbers.} If $a_{\mathrm{flat}}\ge\rho\,a_\tau$
    for the graph predictor ($L=1$), the high-level and the low-level decisions, then
    \[
      \frac{\bar N_{\mathrm{flat}}}{\bar N_{\mathrm{hier}}}\ge\Bigl(\frac\rho3\cdot
        \frac{L_{\mathrm{flat}}}{\max\{1,L_{\mathrm{high}},L_{\mathrm{low}}\}}\Bigr)^{1/\kappa}.
    \] -/)]
theorem certified_ratio {af Lf ag ah Lh al Ll κ δ ρ : ℝ} (hLf : 0 < Lf) (hag : 0 < ag)
    (hah : 0 < ah) (hLh : 0 < Lh) (hal : 0 < al) (hLl : 0 < Ll) (hκ : 0 < κ) (hδ : 0 < δ)
    (hρ : 0 < ρ) (hg : ρ * ag ≤ af) (hh : ρ * ah ≤ af) (hl : ρ * al ≤ af) :
    (ρ / 3 * (Lf / max 1 (max Lh Ll))) ^ (1 / κ) ≤
      certifiedTerm 1 af Lf κ δ /
        max (certifiedTerm 3 ag 1 κ δ)
          (max (certifiedTerm 3 ah Lh κ δ) (certifiedTerm 3 al Ll κ δ)) := by
  set M := max 1 (max Lh Ll) with hM
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hterm : ∀ {a L : ℝ}, 0 < a → 0 < L → L ≤ M → ρ * a ≤ af →
      (ρ / 3 * (Lf / M)) ^ (1 / κ) * certifiedTerm 3 a L κ δ ≤ certifiedTerm 1 af Lf κ δ := by
    intro a L ha hL hLM haf
    unfold certifiedTerm
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    calc ρ / 3 * (Lf / M) * (3 * a * L / δ) = (ρ * a) * Lf * (L / M) / δ := by ring
      _ ≤ af * Lf * 1 / δ := by
          have h1 : L / M ≤ 1 := (div_le_one hM0).2 hLM
          have h2 : 0 < af := lt_of_lt_of_le (mul_pos hρ ha) haf
          gcongr
      _ = 1 * af * Lf / δ := by ring
  have hpos : 0 < certifiedTerm 3 ag 1 κ δ :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [le_div_iff₀ (lt_of_lt_of_le hpos (le_max_left _ _))]
  rcases max_choice (certifiedTerm 3 ag 1 κ δ)
    (max (certifiedTerm 3 ah Lh κ δ) (certifiedTerm 3 al Ll κ δ)) with h | h
  · rw [h]
    exact hterm hag one_pos (le_max_left _ _) hg
  · rw [h]
    rcases max_choice (certifiedTerm 3 ah Lh κ δ) (certifiedTerm 3 al Ll κ δ) with h' | h'
    · rw [h']
      exact hterm hah hLh ((le_max_left _ _).trans (le_max_right _ _)) hh
    · rw [h']
      exact hterm hal hLl ((le_max_right _ _).trans (le_max_right _ _)) hl

end LeanStatProve.Hier
