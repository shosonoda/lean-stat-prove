import LeanStatProve.Hier.Setting.Decision
import LeanStatProve.ToMathlib.Pinsker

/-!
# From imitation error to top-`k` omission probability

* `topk_omission_margin` is `lem:kl-topk` of the paper (with its constant `c(C, β)` and its
  exponent `β / (β + 2)`).
* `topk_omission_sqrt` needs no margin condition and has exponent `1 / 2`.
* `topk_omission_margin_sharp` uses the margin condition and has exponent
  `(β + 1) / (β + 2)`.
* `topk_omission_logloss` bounds the omission probability by the log-loss risk divided by
  `log (k + 1)`; `topk_omission_deterministic` is the case of a deterministic teacher.

The first three bounds are proved in the same way: a pointwise bound of the excess omission
`q(T_k(π)ᶜ) - q(T_k(q)ᶜ)` by `c₀ + c₁ * KL(q ‖ π) + c₂ * 1{Δ ≤ u}` (`excess_le_*`, from
`massOutside_sub_le_l1`, `gap_le_l1_of_ne` and Pinsker's inequality) is integrated
(`omissionProb_le_affine`), and the free parameters are optimized (`exists_margin_opt`,
`exists_margin_sharp_opt`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace LeanStatProve.Hier

section Pointwise

variable {A : Type*} [Fintype A] [DecidableEq A]

@[blueprint "lem:ce-eq-ent-add-kl"
  (statement := /-- For probability vectors $Q,P$ with $Q\ll P$,
    $\mathrm{CE}(Q,P)=H(Q)+\mathrm{KL}(Q\|P)$. -/)]
theorem ceFin_eq_entFin_add_klFin {Q P : A → ℝ} (hQ : IsPMF Q) (hP : IsPMF P)
    (hac : ∀ a, P a = 0 → Q a = 0) : ceFin Q P = entFin Q + klFin Q P := by
  /-- Termwise, $-Q(a)\log P(a)=-Q(a)\log Q(a)+Q(a)\log\frac{Q(a)}{P(a)}$: if $Q(a)=0$ all
  terms vanish, and otherwise $P(a)\ne 0$ and $\log\frac{Q(a)}{P(a)}=\log Q(a)-\log P(a)$. -/
  have h : ∀ a, Q a * Real.log (P a)
      = Q a * Real.log (Q a) - Q a * Real.log (Q a / P a) := by
    intro a
    by_cases hQa : Q a = 0
    · simp [hQa]
    · have hPa : P a ≠ 0 := fun hP0 => hQa (hac a hP0)
      rw [Real.log_div hQa hPa]
      ring
  unfold ceFin entFin klFin
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_sub_distrib]
  ring

@[blueprint "lem:klfin-nonneg"
  (statement := /-- $\mathrm{KL}(Q\|P)\ge 0$ for probability vectors with $Q\ll P$. -/)]
theorem klFin_nonneg {Q P : A → ℝ} (hQ : IsPMF Q) (hP : IsPMF P)
    (hac : ∀ a, P a = 0 → Q a = 0) : 0 ≤ klFin Q P := by
  /-- By Pinsker's inequality, $0\le\|Q-P\|_1^2\le 2\,\mathrm{KL}(Q\|P)$. -/
  have h := pinsker_fin hQ.nonneg hP.nonneg hQ.sum_eq_one hP.sum_eq_one hac
  have h0 : 0 ≤ (∑ a, |Q a - P a|) ^ 2 := sq_nonneg _
  unfold klFin
  linarith

omit [Fintype A] [DecidableEq A] in
@[blueprint "lem:topk-sum-le-sum-of-card-eq"
  (statement := /-- Let $s,t$ be finite sets of the same cardinality and $f$ a real function
    with $f(a)\le f(b)$ for all $a\in s$, $b\in t$. Then
    $\sum_{a\in s}f(a)\le\sum_{b\in t}f(b)$. -/)]
theorem sum_le_sum_of_card_eq {f : A → ℝ} {s t : Finset A} (hcard : s.card = t.card)
    (h : ∀ a ∈ s, ∀ b ∈ t, f a ≤ f b) : ∑ a ∈ s, f a ≤ ∑ b ∈ t, f b := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · /-- If $t$ is empty then so is $s$, and both sums vanish. -/
    have hs : s = ∅ := by
      rw [Finset.card_empty] at hcard
      exact Finset.card_eq_zero.mp hcard
    subst hs
    exact le_rfl
  · /-- Otherwise let $c:=\min_{b\in t}f(b)$. Then
    $\sum_{a\in s}f(a)\le|s|\,c=|t|\,c\le\sum_{b\in t}f(b)$. -/
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image t f ht
    calc ∑ a ∈ s, f a ≤ s.card • f x :=
          Finset.sum_le_card_nsmul s f (f x) fun a ha => h a ha x hx
      _ = t.card • f x := by rw [hcard]
      _ ≤ ∑ b ∈ t, f b := Finset.card_nsmul_le_sum t f (f x) hmin

@[blueprint "lem:topk-mass-outside-nonneg"
  (statement := /-- $p(T^c)\ge 0$ for a probability vector $p$. -/)]
theorem massOutside_nonneg {p : A → ℝ} (hp : IsPMF p) (T : Finset A) : 0 ≤ massOutside p T :=
  Finset.sum_nonneg fun a _ => hp.nonneg a

@[blueprint "lem:topk-mass-outside-le-one"
  (statement := /-- $p(T^c)\le 1$ for a probability vector $p$. -/)]
theorem massOutside_le_one {p : A → ℝ} (hp : IsPMF p) (T : Finset A) : massOutside p T ≤ 1 :=
  calc massOutside p T ≤ ∑ a, p a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hp.nonneg a
    _ = 1 := hp.sum_eq_one

@[blueprint "lem:excess-le-l1"
  (statement := /-- \emph{Excess omission is at most the $\ell_1$ distance.} Let $T_Q$ and
    $T_P$ be top-$k$ lists of the probability vectors $Q$ and $P$. Then
    \[
      0\le Q(T_P^c)-Q(T_Q^c)\le\sum_a|Q(a)-P(a)|=2\,\mathrm{TV}(Q,P).
    \]
    Indeed $Q(T_P^c)-Q(T_Q^c)=Q(T_Q\setminus T_P)-Q(T_P\setminus T_Q)$, the two differences
    have the same cardinality, and $P(T_Q\setminus T_P)\le P(T_P\setminus T_Q)$. -/)]
theorem massOutside_sub_le_l1 {Q P : A → ℝ} {k : ℕ} {TQ TP : Finset A} (hQ : IsPMF Q)
    (hP : IsPMF P) (hTQ : IsTopK Q k TQ) (hTP : IsTopK P k TP) :
    0 ≤ massOutside Q TP - massOutside Q TQ ∧
      massOutside Q TP - massOutside Q TQ ≤ ∑ a, |Q a - P a| := by
  /-- Step 1: $Q(T_P^c)-Q(T_Q^c)=Q(T_Q)-Q(T_P)=Q(T_Q\setminus T_P)-Q(T_P\setminus T_Q)$. -/
  have hX : massOutside Q TP - massOutside Q TQ
      = ∑ a ∈ TQ \ TP, Q a - ∑ a ∈ TP \ TQ, Q a := by
    have h1 : massOutside Q TP = ∑ a, Q a - ∑ a ∈ TP, Q a := by
      unfold massOutside
      rw [← Finset.sum_compl_add_sum TP Q]
      ring
    have h2 : massOutside Q TQ = ∑ a, Q a - ∑ a ∈ TQ, Q a := by
      unfold massOutside
      rw [← Finset.sum_compl_add_sum TQ Q]
      ring
    rw [h1, h2, Finset.sum_sdiff_sub_sum_sdiff]
    ring
  /-- Step 2: the two differences have the same cardinality since $|T_Q|=|T_P|=k$. -/
  have hcard : (TQ \ TP).card = (TP \ TQ).card :=
    Finset.card_sdiff_comm (hTQ.1.trans hTP.1.symm)
  /-- Step 3: $Q(T_P\setminus T_Q)\le Q(T_Q\setminus T_P)$, because every element of
  $T_Q$ has a $Q$-value at least that of every element outside $T_Q$. -/
  have hQle : ∑ a ∈ TP \ TQ, Q a ≤ ∑ a ∈ TQ \ TP, Q a :=
    sum_le_sum_of_card_eq hcard.symm fun a ha b hb =>
      hTQ.2 b (Finset.mem_sdiff.mp hb).1 a (Finset.mem_sdiff.mp ha).2
  /-- Step 4: symmetrically $P(T_Q\setminus T_P)\le P(T_P\setminus T_Q)$. -/
  have hPle : ∑ a ∈ TQ \ TP, P a ≤ ∑ a ∈ TP \ TQ, P a :=
    sum_le_sum_of_card_eq hcard fun a ha b hb =>
      hTP.2 b (Finset.mem_sdiff.mp hb).1 a (Finset.mem_sdiff.mp ha).2
  /-- Step 5: $Q(T_Q\setminus T_P)-Q(T_P\setminus T_Q)
  =(Q-P)(T_Q\setminus T_P)+[P(T_Q\setminus T_P)-P(T_P\setminus T_Q)]
  +(P-Q)(T_P\setminus T_Q)$; the bracket is nonpositive and the outer terms are bounded by
  the sums of $|Q-P|$ over the two disjoint differences. -/
  have h1 : ∑ a ∈ TQ \ TP, Q a - ∑ a ∈ TQ \ TP, P a ≤ ∑ a ∈ TQ \ TP, |Q a - P a| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => le_abs_self _
  have h2 : ∑ a ∈ TP \ TQ, P a - ∑ a ∈ TP \ TQ, Q a ≤ ∑ a ∈ TP \ TQ, |Q a - P a| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by
      rw [abs_sub_comm]
      exact le_abs_self _
  have h3 : ∑ a ∈ TQ \ TP, |Q a - P a| + ∑ a ∈ TP \ TQ, |Q a - P a|
      ≤ ∑ a, |Q a - P a| := by
    rw [← Finset.sum_union disjoint_sdiff_sdiff]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun a _ _ => abs_nonneg _
  rw [hX]
  constructor <;> linarith

@[blueprint "lem:gap-le-l1"
  (statement := /-- If the top-$k$ lists $T_Q\ne T_P$ differ and $\Delta$ is a lower bound of
    the gap of $Q$ at $T_Q$, then $\Delta\le\sum_a|Q(a)-P(a)|$: choose
    $a\in T_Q\setminus T_P$, $b\in T_P\setminus T_Q$; then $\Delta\le Q(a)-Q(b)$ and
    $P(b)\ge P(a)$. -/)]
theorem gap_le_l1_of_ne {Q P : A → ℝ} {k : ℕ} {TQ TP : Finset A} {Δ : ℝ}
    (hTQ : IsTopK Q k TQ) (hTP : IsTopK P k TP) (hΔ : IsGapLB Q TQ Δ) (hne : TQ ≠ TP) :
    Δ ≤ ∑ a, |Q a - P a| := by
  /-- Step 1: since $T_Q\ne T_P$ have the same cardinality, there are
  $a\in T_Q\setminus T_P$ and $b\in T_P\setminus T_Q$. -/
  obtain ⟨a, haQ, haP⟩ : ∃ a ∈ TQ, a ∉ TP := by
    by_contra hcon
    refine hne (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (hTP.1.trans hTQ.1.symm).le)
    by_contra hx'
    exact hcon ⟨x, hx, hx'⟩
  have hcard : (TQ \ TP).card = (TP \ TQ).card :=
    Finset.card_sdiff_comm (hTQ.1.trans hTP.1.symm)
  have hpos : 0 < (TP \ TQ).card := by
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ⟨haQ, haP⟩⟩
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  obtain ⟨hbP, hbQ⟩ := Finset.mem_sdiff.mp hb
  have hab : a ≠ b := by
    rintro rfl
    exact haP hbP
  /-- Step 2: $\Delta\le Q(a)-Q(b)$ and $P(a)\le P(b)$, hence
  $\Delta\le(Q(a)-P(a))+(P(b)-Q(b))\le|Q(a)-P(a)|+|Q(b)-P(b)|\le\sum_x|Q(x)-P(x)|$. -/
  have h1 := hΔ a haQ b hbQ
  have h2 := hTP.2 b hbP a haP
  have h3 : |Q a - P a| + |Q b - P b| ≤ ∑ x, |Q x - P x| :=
    calc |Q a - P a| + |Q b - P b| = ∑ x ∈ ({a, b} : Finset A), |Q x - P x| := by
          rw [Finset.sum_pair hab]
      _ ≤ ∑ x, |Q x - P x| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun x _ _ => abs_nonneg _
  have h4 := le_abs_self (Q a - P a)
  have h5 := neg_abs_le (Q b - P b)
  linarith

@[blueprint "lem:outside-topk-le"
  (statement := /-- An action outside a top-$k$ list of a probability vector $P$ has
    probability at most $1/(k+1)$. -/)]
theorem le_inv_of_notMem_topK {P : A → ℝ} {k : ℕ} {T : Finset A} (hP : IsPMF P)
    (hT : IsTopK P k T) {a : A} (ha : a ∉ T) : P a ≤ 1 / ((k : ℝ) + 1) := by
  /-- Step 1: each of the $k$ elements of $T$ has probability at least $P(a)$, so
  $k\,P(a)\le P(T)$. -/
  have h1 : (k : ℝ) * P a ≤ ∑ x ∈ T, P x := by
    have h := Finset.card_nsmul_le_sum T P (P a) fun x hx => hT.2 x hx a ha
    rwa [hT.1, nsmul_eq_mul] at h
  /-- Step 2: $P(a)+P(T)=P(T\cup\{a\})\le 1$, hence $(k+1)P(a)\le 1$. -/
  have h2 : P a + ∑ x ∈ T, P x ≤ 1 :=
    calc P a + ∑ x ∈ T, P x = ∑ x ∈ insert a T, P x := (Finset.sum_insert ha).symm
      _ ≤ ∑ x, P x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun x _ _ => hP.nonneg x
      _ = 1 := hP.sum_eq_one
  rw [le_div_iff₀ (by positivity)]
  linarith

@[blueprint "lem:omission-le-ce"
  (statement := /-- \emph{Omission is paid for in log-loss.} If $T_P$ is a top-$k$ list of
    the student $P$ and $Q\ll P$, then
    $Q(T_P^c)\,\log(k+1)\le\mathrm{CE}(Q,P)$. -/)]
theorem massOutside_mul_log_le_ceFin {Q P : A → ℝ} {k : ℕ} {TP : Finset A} (hQ : IsPMF Q)
    (hP : IsPMF P) (hac : ∀ a, P a = 0 → Q a = 0) (hTP : IsTopK P k TP) :
    massOutside Q TP * Real.log ((k : ℝ) + 1) ≤ ceFin Q P := by
  /-- Step 1: every term $-Q(a)\log P(a)$ of the cross entropy is nonnegative, because
  $0\le P(a)\le 1$. -/
  have hP1 : ∀ a, P a ≤ 1 := fun a => by
    rw [← hP.sum_eq_one]
    exact Finset.single_le_sum (fun b _ => hP.nonneg b) (Finset.mem_univ a)
  have hnn : ∀ a, 0 ≤ -(Q a * Real.log (P a)) := fun a => by
    have h := Real.log_nonpos (hP.nonneg a) (hP1 a)
    nlinarith [hQ.nonneg a]
  /-- Step 2: for $a\notin T_P$ we have $P(a)\le 1/(k+1)$, hence
  $-Q(a)\log P(a)\ge Q(a)\log(k+1)$ (trivially if $Q(a)=0$; otherwise $P(a)>0$). -/
  have hout : ∀ a ∈ TPᶜ, Q a * Real.log ((k : ℝ) + 1) ≤ -(Q a * Real.log (P a)) := by
    intro a ha
    rw [Finset.mem_compl] at ha
    by_cases hQa : Q a = 0
    · simp [hQa]
    · have hPa : 0 < P a := lt_of_le_of_ne (hP.nonneg a) fun h0 => hQa (hac a h0.symm)
      have hle := le_inv_of_notMem_topK hP hTP ha
      have hlog : Real.log (P a) ≤ -Real.log ((k : ℝ) + 1) := by
        have h := Real.log_le_log hPa hle
        rwa [one_div, Real.log_inv] at h
      have h := mul_le_mul_of_nonneg_left hlog (hQ.nonneg a)
      linarith [mul_neg (Q a) (Real.log ((k : ℝ) + 1))]
  /-- Step 3: sum over $a\notin T_P$ and drop the remaining nonnegative terms. -/
  calc massOutside Q TP * Real.log ((k : ℝ) + 1)
      = ∑ a ∈ TPᶜ, Q a * Real.log ((k : ℝ) + 1) := by
        unfold massOutside
        rw [Finset.sum_mul]
    _ ≤ ∑ a ∈ TPᶜ, -(Q a * Real.log (P a)) := Finset.sum_le_sum hout
    _ ≤ ∑ a, -(Q a * Real.log (P a)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hnn a
    _ = ceFin Q P := by
        unfold ceFin
        rw [Finset.sum_neg_distrib]

@[blueprint "lem:eta-le-ent"
  (statement := /-- The teacher top-$k$ mass loss is at most its entropy over $\log(k+1)$:
    $Q(T_Q^c)\,\log(k+1)\le H(Q)$ for a top-$k$ list $T_Q$ of $Q$. -/)]
theorem massOutside_mul_log_le_entFin {Q : A → ℝ} {k : ℕ} {TQ : Finset A} (hQ : IsPMF Q)
    (hTQ : IsTopK Q k TQ) : massOutside Q TQ * Real.log ((k : ℝ) + 1) ≤ entFin Q := by
  /-- Apply the cross-entropy bound with $P=Q$: $\mathrm{CE}(Q,Q)=H(Q)$. -/
  have h := massOutside_mul_log_le_ceFin hQ hQ (fun _ h0 => h0) hTQ
  unfold ceFin at h
  unfold entFin
  exact h

@[blueprint "lem:topk-ent-eq-zero"
  (statement := /-- A point mass has entropy zero: if $Q$ is a probability vector with
    $Q(a_0)=1$, then $H(Q)=0$. -/)]
theorem entFin_eq_zero_of_eq_one {Q : A → ℝ} (hQ : IsPMF Q) {a₀ : A} (h : Q a₀ = 1) :
    entFin Q = 0 := by
  /-- All other entries vanish, since $Q(a_0)+Q(a)\le\sum_x Q(x)=1$ and $Q(a)\ge 0$. -/
  have hz : ∀ a, a ≠ a₀ → Q a = 0 := by
    intro a ha
    have h1 : Q a₀ + Q a ≤ 1 :=
      calc Q a₀ + Q a = ∑ x ∈ ({a₀, a} : Finset A), Q x := (Finset.sum_pair ha.symm).symm
        _ ≤ ∑ x, Q x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun x _ _ => hQ.nonneg x
        _ = 1 := hQ.sum_eq_one
    linarith [hQ.nonneg a]
  /-- Every term $Q(a)\log Q(a)$ vanishes: $\log 1=0$ at $a_0$ and $Q(a)=0$ elsewhere. -/
  unfold entFin
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a = a₀
  · rw [ha, h, Real.log_one, mul_zero]
  · rw [hz a ha, zero_mul]

@[blueprint "lem:topk-excess-le-kl-sqrt"
  (statement := /-- For top-$k$ lists $T_Q,T_P$ of probability vectors $Q\ll P$ and every
    $t>0$,
    \[
      Q(T_P^c)-Q(T_Q^c)\le\frac t2+\frac1t\,\mathrm{KL}(Q\|P).
    \]
    Indeed the left-hand side is at most $\ell:=\|Q-P\|_1$, and
    $\ell\le\frac t2+\frac{\ell^2}{2t}\le\frac t2+\frac1t\mathrm{KL}(Q\|P)$ by
    Pinsker's inequality. -/)]
theorem excess_le_half_add_klFin_div {Q P : A → ℝ} {k : ℕ} {TQ TP : Finset A} {t : ℝ}
    (hQ : IsPMF Q) (hP : IsPMF P) (hac : ∀ a, P a = 0 → Q a = 0) (hTQ : IsTopK Q k TQ)
    (hTP : IsTopK P k TP) (ht : 0 < t) :
    massOutside Q TP - massOutside Q TQ ≤ t / 2 + 1 / t * klFin Q P := by
  /-- Step 1: the excess is at most $\ell=\|Q-P\|_1$, and $\ell^2\le 2\,\mathrm{KL}$. -/
  have hX := (massOutside_sub_le_l1 hQ hP hTQ hTP).2
  have hpin : (∑ a, |Q a - P a|) ^ 2 ≤ 2 * klFin Q P :=
    pinsker_fin hQ.nonneg hP.nonneg hQ.sum_eq_one hP.sum_eq_one hac
  /-- Step 2: $\frac t2+\frac1t\mathrm{KL}-\ell
  =\frac{(\ell-t)^2+(2\mathrm{KL}-\ell^2)}{2t}\ge 0$. -/
  have key : ∀ L K : ℝ, L ^ 2 ≤ 2 * K → L ≤ t / 2 + 1 / t * K := by
    intro L K hLK
    have h : t / 2 + 1 / t * K - L = ((L - t) ^ 2 + (2 * K - L ^ 2)) / (2 * t) := by
      field_simp
      ring
    have h0 : 0 ≤ ((L - t) ^ 2 + (2 * K - L ^ 2)) / (2 * t) :=
      div_nonneg (by nlinarith [sq_nonneg (L - t)]) (by positivity)
    linarith
  exact hX.trans (key _ _ hpin)

@[blueprint "lem:topk-excess-le-kl-margin"
  (statement := /-- Let $T_Q,T_P$ be top-$k$ lists of probability vectors $Q\ll P$ and
    $\Delta$ a lower bound of the gap of $Q$ at $T_Q$. For every $u>0$,
    \[
      Q(T_P^c)-Q(T_Q^c)\le\frac{2}{u^2}\,\mathrm{KL}(Q\|P)+\mathbf 1\{\Delta\le u\}.
    \]
    Indeed the left-hand side is $0$ if $T_Q=T_P$ and at most $1$ otherwise; if
    $T_Q\ne T_P$ and $\Delta>u$ then $u<\Delta\le\|Q-P\|_1$, so
    $1\le\|Q-P\|_1^2/u^2\le 2\,\mathrm{KL}(Q\|P)/u^2$. -/)]
theorem excess_le_ind_add_klFin {Q P : A → ℝ} {k : ℕ} {TQ TP : Finset A} {Δ u : ℝ}
    (hQ : IsPMF Q) (hP : IsPMF P) (hac : ∀ a, P a = 0 → Q a = 0) (hTQ : IsTopK Q k TQ)
    (hTP : IsTopK P k TP) (hΔ : IsGapLB Q TQ Δ) (hu : 0 < u) :
    massOutside Q TP - massOutside Q TQ
      ≤ 2 / u ^ 2 * klFin Q P + (if Δ ≤ u then 1 else 0) := by
  have hK := klFin_nonneg hQ hP hac
  have hpin : (∑ a, |Q a - P a|) ^ 2 ≤ 2 * klFin Q P :=
    pinsker_fin hQ.nonneg hP.nonneg hQ.sum_eq_one hP.sum_eq_one hac
  have hterm : 0 ≤ 2 / u ^ 2 * klFin Q P := mul_nonneg (by positivity) hK
  by_cases heq : TQ = TP
  · /-- Case $T_Q=T_P$: the left-hand side is $0$. -/
    have h0 : massOutside Q TP - massOutside Q TQ = 0 := by rw [heq, sub_self]
    have hind : (0 : ℝ) ≤ if Δ ≤ u then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · /-- Case $T_Q\ne T_P$: then $\Delta\le\|Q-P\|_1$, and the left-hand side is at
    most $1$. -/
    have hgap := gap_le_l1_of_ne hTQ hTP hΔ heq
    have hX1 : massOutside Q TP - massOutside Q TQ ≤ 1 := by
      linarith [massOutside_le_one hQ TP, massOutside_nonneg hQ TQ]
    by_cases hΔu : Δ ≤ u
    · rw [ite_eq_left hΔu]
      linarith
    · /-- If moreover $\Delta>u$, then $u^2<\|Q-P\|_1^2\le 2\,\mathrm{KL}$. -/
      rw [ite_eq_right hΔu, add_zero]
      have hLu : u ≤ ∑ a, |Q a - P a| := (not_le.mp hΔu).le.trans hgap
      have hsq : u ^ 2 ≤ (∑ a, |Q a - P a|) ^ 2 := pow_le_pow_left₀ hu.le hLu 2
      have h1 : 1 ≤ 2 / u ^ 2 * klFin Q P := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      linarith

@[blueprint "lem:topk-excess-le-kl-sharp"
  (statement := /-- Let $T_Q,T_P$ be top-$k$ lists of probability vectors $Q\ll P$ and
    $\Delta$ a lower bound of the gap of $Q$ at $T_Q$. For all $t,u>0$,
    \[
      Q(T_P^c)-Q(T_Q^c)\le\Bigl(t+\frac2u\Bigr)\mathrm{KL}(Q\|P)
        +\frac{1}{2t}\,\mathbf 1\{\Delta\le u\}.
    \]
    Indeed with $\ell:=\|Q-P\|_1$ the left-hand side is $0$ if $T_Q=T_P$ and at most
    $\ell$ otherwise, in which case $\Delta\le\ell$; if $\Delta\le u$ use
    $\ell\le\frac t2\ell^2+\frac1{2t}$, and if $\Delta>u$ use $\ell\le\ell^2/u$;
    finally $\ell^2\le 2\,\mathrm{KL}(Q\|P)$. -/)]
theorem excess_le_sharp {Q P : A → ℝ} {k : ℕ} {TQ TP : Finset A} {Δ t u : ℝ}
    (hQ : IsPMF Q) (hP : IsPMF P) (hac : ∀ a, P a = 0 → Q a = 0) (hTQ : IsTopK Q k TQ)
    (hTP : IsTopK P k TP) (hΔ : IsGapLB Q TQ Δ) (ht : 0 < t) (hu : 0 < u) :
    massOutside Q TP - massOutside Q TQ
      ≤ (t + 2 / u) * klFin Q P + 1 / (2 * t) * (if Δ ≤ u then 1 else 0) := by
  have hK := klFin_nonneg hQ hP hac
  have hpin : (∑ a, |Q a - P a|) ^ 2 ≤ 2 * klFin Q P :=
    pinsker_fin hQ.nonneg hP.nonneg hQ.sum_eq_one hP.sum_eq_one hac
  have hXL := (massOutside_sub_le_l1 hQ hP hTQ hTP).2
  have hsplit : (t + 2 / u) * klFin Q P = t * klFin Q P + 2 / u * klFin Q P := by ring
  have htK : 0 ≤ t * klFin Q P := mul_nonneg ht.le hK
  have huK : 0 ≤ 2 / u * klFin Q P := mul_nonneg (by positivity) hK
  by_cases heq : TQ = TP
  · /-- Case $T_Q=T_P$: the left-hand side is $0$. -/
    have h0 : massOutside Q TP - massOutside Q TQ = 0 := by rw [heq, sub_self]
    have hind : (0 : ℝ) ≤ 1 / (2 * t) * (if Δ ≤ u then 1 else 0) := by
      split_ifs <;> positivity
    linarith
  · /-- Case $T_Q\ne T_P$: then $\Delta\le\ell$ and the left-hand side is at most
    $\ell$. -/
    have hgap := gap_le_l1_of_ne hTQ hTP hΔ heq
    generalize (∑ a, |Q a - P a|) = L at hpin hXL hgap
    by_cases hΔu : Δ ≤ u
    · /-- If $\Delta\le u$: $\ell\le\frac t2\ell^2+\frac1{2t}\le t\,\mathrm{KL}
      +\frac1{2t}$, since $\frac t2\ell^2+\frac1{2t}-\ell=\frac{(t\ell-1)^2}{2t}$. -/
      rw [ite_eq_left hΔu, mul_one]
      have h : t * (L ^ 2 / 2) + 1 / (2 * t) - L = (t * L - 1) ^ 2 / (2 * t) := by
        field_simp
        ring
      have h0 : 0 ≤ (t * L - 1) ^ 2 / (2 * t) := by positivity
      have h1 : t * (L ^ 2 / 2) ≤ t * klFin Q P :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      linarith
    · /-- If $\Delta>u$: $u<\ell$, so $\ell\le\ell^2/u\le 2\,\mathrm{KL}/u$. -/
      rw [ite_eq_right hΔu, mul_zero, add_zero]
      have hLu : u ≤ L := (not_le.mp hΔu).le.trans hgap
      have hL0 : 0 ≤ L := hu.le.trans hLu
      have h1 : L ≤ 2 / u * klFin Q P := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hu]
        nlinarith [mul_le_mul_of_nonneg_left hLu hL0]
      linarith

@[blueprint "lem:topk-margin-opt"
  (statement := /-- \emph{Optimization of the threshold.} For $C,\beta,e>0$ and
    $u:=(4e/(\beta C))^{1/(\beta+2)}$,
    \[
      C u^{\beta}+\frac{2e}{u^2}=c(C,\beta)\,e^{\beta/(\beta+2)},\qquad
      c(C,\beta)=C^{2/(\beta+2)}\Bigl[\bigl(\tfrac4\beta\bigr)^{\beta/(\beta+2)}
        +2\bigl(\tfrac\beta4\bigr)^{2/(\beta+2)}\Bigr].
    \] -/)]
theorem exists_margin_opt {C β e : ℝ} (hC : 0 < C) (hβ : 0 < β) (he : 0 < e) :
    ∃ u : ℝ, 0 < u ∧ C * u ^ β + 2 * e / u ^ 2 = cMargin C β * e ^ (β / (β + 2)) := by
  /-- Write $C=e^{\gamma}$, $e=e^{\varepsilon}$ and
  $u=\exp\bigl((\log 4+\varepsilon-\log\beta-\gamma)/(\beta+2)\bigr)$; then both
  sides are sums of two exponentials, and the exponents agree. -/
  obtain ⟨lc, rfl⟩ : ∃ lc, C = Real.exp lc := ⟨Real.log C, (Real.exp_log hC).symm⟩
  obtain ⟨le, rfl⟩ : ∃ le, e = Real.exp le := ⟨Real.log e, (Real.exp_log he).symm⟩
  have hβ2 : β + 2 ≠ 0 := by positivity
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (Real.log 4 + le - Real.log β - lc) / (β + 2) := ⟨_, rfl⟩
  have e1 : lc + U * β = lc * (2 / (β + 2)) + (Real.log 4 - Real.log β) * (β / (β + 2))
      + le * (β / (β + 2)) := by
    rw [hU]
    field_simp
    ring
  have e2 : le - (U + U) = lc * (2 / (β + 2)) + (Real.log β - Real.log 4) * (2 / (β + 2))
      + le * (β / (β + 2)) := by
    rw [hU]
    field_simp
    ring
  have f1 : Real.exp lc * Real.exp U ^ β = Real.exp lc ^ (2 / (β + 2))
      * (4 / β) ^ (β / (β + 2)) * Real.exp le ^ (β / (β + 2)) := by
    rw [← Real.exp_mul, ← Real.exp_add, e1, Real.exp_add, Real.exp_add,
      Real.rpow_def_of_pos (div_pos four_pos hβ), Real.log_div four_ne_zero hβ.ne',
      ← Real.exp_mul, ← Real.exp_mul]
  have f2 : Real.exp le / Real.exp U ^ 2 = Real.exp lc ^ (2 / (β + 2))
      * (β / 4) ^ (2 / (β + 2)) * Real.exp le ^ (β / (β + 2)) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_sub, e2, Real.exp_add, Real.exp_add,
      Real.rpow_def_of_pos (div_pos hβ four_pos), Real.log_div hβ.ne' four_ne_zero,
      ← Real.exp_mul, ← Real.exp_mul]
  refine ⟨Real.exp U, Real.exp_pos _, ?_⟩
  unfold cMargin
  rw [f1, mul_div_assoc, f2]
  ring

@[blueprint "lem:topk-margin-sharp-opt"
  (statement := /-- \emph{Optimization of the two thresholds.} For $C,\beta,e>0$ there are
    $t,u>0$ with
    \[
      \Bigl(t+\frac2u\Bigr)e+\frac{C u^{\beta}}{2t}
        =c'(C,\beta)\,e^{(\beta+1)/(\beta+2)},\qquad
      c'(C,\beta)=2^{(\beta+1)/(\beta+2)}C^{1/(\beta+2)}
        \Bigl[\bigl(\tfrac2\beta\bigr)^{\beta/(\beta+2)}
        +\bigl(\tfrac\beta2\bigr)^{2/(\beta+2)}\Bigr],
    \]
    namely $u=(8e/(\beta^2C))^{1/(\beta+2)}$ and $t=\sqrt{C u^{\beta}/(2e)}$, for which
    $t e+C u^\beta/(2t)=\sqrt{2Ce}\,u^{\beta/2}$. -/)]
theorem exists_margin_sharp_opt {C β e : ℝ} (hC : 0 < C) (hβ : 0 < β) (he : 0 < e) :
    ∃ t : ℝ, 0 < t ∧ ∃ u : ℝ, 0 < u ∧
      (t + 2 / u) * e + C * u ^ β / (2 * t)
        = cMarginSharp C β * e ^ ((β + 1) / (β + 2)) := by
  /-- Write $C=e^{\gamma}$, $e=e^{\varepsilon}$, $u=e^{U}$, $t=e^{T}$ with
  $U=(3\log 2+\varepsilon-2\log\beta-\gamma)/(\beta+2)$ and
  $T=(\gamma+\beta U-\log 2-\varepsilon)/2$. Let $R_1,R_2$ be the exponents of the two
  terms of the right-hand side. -/
  obtain ⟨lc, rfl⟩ : ∃ lc, C = Real.exp lc := ⟨Real.log C, (Real.exp_log hC).symm⟩
  obtain ⟨le, rfl⟩ : ∃ le, e = Real.exp le := ⟨Real.log e, (Real.exp_log he).symm⟩
  have hβ2 : β + 2 ≠ 0 := by positivity
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  obtain ⟨U, hU⟩ : ∃ U : ℝ,
      U = (3 * Real.log 2 + le - 2 * Real.log β - lc) / (β + 2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (lc + U * β - Real.log 2 - le) / 2 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = Real.log 2 * ((β + 1) / (β + 2)) + lc * (1 / (β + 2))
      + (Real.log 2 - Real.log β) * (β / (β + 2)) + le * ((β + 1) / (β + 2)) := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ, R₂ = Real.log 2 * ((β + 1) / (β + 2)) + lc * (1 / (β + 2))
      + (Real.log β - Real.log 2) * (2 / (β + 2)) + le * ((β + 1) / (β + 2)) := ⟨_, rfl⟩
  /-- Step 1: $T+\varepsilon=R_1-\log 2$, $\gamma+\beta U-T=R_1$ and
  $\log 2+\varepsilon-U=R_2$. -/
  have e1 : T + le = R₁ - Real.log 2 := by
    rw [hT, hU, hR₁]
    field_simp
    ring
  have e2 : lc + U * β - T = R₁ := by
    rw [hT, hU, hR₁]
    field_simp
    ring
  have e3 : Real.log 2 + le - U = R₂ := by
    rw [hU, hR₂]
    field_simp
    ring
  /-- Step 2: hence $t e=C u^{\beta}/(2t)=e^{R_1}/2$ and $2e/u=e^{R_2}$. -/
  have f1 : Real.exp T * Real.exp le = Real.exp R₁ / 2 := by
    rw [← Real.exp_add, e1, Real.exp_sub, h2]
  have f2 : Real.exp lc * Real.exp U ^ β / (2 * Real.exp T) = Real.exp R₁ / 2 := by
    rw [← Real.exp_mul, ← Real.exp_add, mul_comm 2 (Real.exp T), ← div_div, ← Real.exp_sub,
      e2]
  have f3 : 2 / Real.exp U * Real.exp le = Real.exp R₂ := by
    rw [← e3, Real.exp_sub, Real.exp_add, h2]
    ring
  /-- Step 3: $e^{R_1}$ and $e^{R_2}$ are the two terms of
  $c'(C,\beta)\,e^{(\beta+1)/(\beta+2)}$. -/
  have g1 : Real.exp R₁ = (2 : ℝ) ^ ((β + 1) / (β + 2)) * Real.exp lc ^ (1 / (β + 2))
      * (2 / β) ^ (β / (β + 2)) * Real.exp le ^ ((β + 1) / (β + 2)) := by
    rw [hR₁, Real.exp_add, Real.exp_add, Real.exp_add, Real.rpow_def_of_pos two_pos,
      Real.rpow_def_of_pos (div_pos two_pos hβ), Real.log_div two_ne_zero hβ.ne',
      ← Real.exp_mul, ← Real.exp_mul]
  have g2 : Real.exp R₂ = (2 : ℝ) ^ ((β + 1) / (β + 2)) * Real.exp lc ^ (1 / (β + 2))
      * (β / 2) ^ (2 / (β + 2)) * Real.exp le ^ ((β + 1) / (β + 2)) := by
    rw [hR₂, Real.exp_add, Real.exp_add, Real.exp_add, Real.rpow_def_of_pos two_pos,
      Real.rpow_def_of_pos (div_pos hβ two_pos), Real.log_div hβ.ne' two_ne_zero,
      ← Real.exp_mul, ← Real.exp_mul]
  refine ⟨Real.exp T, Real.exp_pos _, Real.exp U, Real.exp_pos _, ?_⟩
  unfold cMarginSharp
  rw [add_mul, f1, f2, f3, g1, g2]
  ring

end Pointwise

section Integrated

variable {S A : Type*} [MeasurableSpace S] [Fintype A] [DecidableEq A]
  {μ : Measure S} {q π : S → A → ℝ} {TQ TP : S → Finset A} {k : ℕ}

@[blueprint "lem:topk-mass-outside-measurable"
  (statement := /-- If $s\mapsto q(a\mid s)$ is measurable for every $a$ and the lists
    $K(s)$ are measurable, then $s\mapsto q(K(s)^c\mid s)$ is measurable. -/)]
theorem measurable_massOutside (hq : ∀ a, Measurable fun s => q s a) {K : S → Finset A}
    (hK : MeasurableList K) : Measurable fun s => massOutside (q s) (K s) := by
  /-- $q(K(s)^c\mid s)=\sum_a\mathbf 1\{a\notin K(s)\}\,q(a\mid s)$ is a finite sum of
  measurable functions. -/
  have h : (fun s => massOutside (q s) (K s))
      = fun s => ∑ a, if a ∈ K s then 0 else q s a := by
    funext s
    have h1 : ∑ a ∈ (K s)ᶜ, (if a ∈ K s then 0 else q s a) = ∑ a ∈ (K s)ᶜ, q s a :=
      Finset.sum_congr rfl fun a ha => ite_eq_right (Finset.mem_compl.mp ha)
    have h2 : ∑ a ∈ K s, (if a ∈ K s then (0 : ℝ) else q s a) = 0 :=
      Finset.sum_eq_zero fun a ha => ite_eq_left ha
    unfold massOutside
    rw [← Finset.sum_compl_add_sum (K s) fun a => if a ∈ K s then 0 else q s a, h1, h2,
      add_zero]
  rw [h]
  exact Finset.measurable_sum _ fun a _ => Measurable.ite (hK a) measurable_const (hq a)

@[blueprint "lem:topk-mass-outside-integrable"
  (statement := /-- For a finite measure $\mu$, a measurable family of probability vectors
    $q(\cdot\mid s)$ and measurable lists $K(s)$, the function $s\mapsto q(K(s)^c\mid s)$
    is $\mu$-integrable (it is measurable with values in $[0,1]$). -/)]
theorem integrable_massOutside [IsFiniteMeasure μ] (hq : ∀ s, IsPMF (q s))
    (hqm : ∀ a, Measurable fun s => q s a) {K : S → Finset A} (hK : MeasurableList K) :
    Integrable (fun s => massOutside (q s) (K s)) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_massOutside hqm hK).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (massOutside_nonneg (hq s) _)]
  exact massOutside_le_one (hq s) _

@[blueprint "lem:topk-omission-le-add-integral"
  (statement := /-- Let $\mu$ be a finite measure, $q$ a measurable family of probability
    vectors and $K,K'$ measurable lists. If $F$ is $\mu$-integrable and
    $q(K'(s)^c\mid s)-q(K(s)^c\mid s)\le F(s)$ for all $s$, then
    $\int q(K'(s)^c\mid s)\,\mu(ds)\le\int q(K(s)^c\mid s)\,\mu(ds)+\int F\,d\mu$. -/)]
theorem omissionProb_le_add_integral [IsFiniteMeasure μ] (hq : ∀ s, IsPMF (q s))
    (hqm : ∀ a, Measurable fun s => q s a) (hTQm : MeasurableList TQ)
    (hTPm : MeasurableList TP) {F : S → ℝ} (hF : Integrable F μ)
    (h : ∀ s, massOutside (q s) (TP s) - massOutside (q s) (TQ s) ≤ F s) :
    omissionProb μ q TP ≤ omissionProb μ q TQ + ∫ s, F s ∂μ := by
  have hP : Integrable (fun s => massOutside (q s) (TP s)) μ :=
    integrable_massOutside hq hqm hTPm
  have hQ : Integrable (fun s => massOutside (q s) (TQ s)) μ :=
    integrable_massOutside hq hqm hTQm
  have hle : ∀ s, massOutside (q s) (TP s) ≤ massOutside (q s) (TQ s) + F s := fun s => by
    linarith [h s]
  unfold omissionProb
  rw [← integral_add hQ hF]
  exact integral_mono hP (hQ.add hF) hle

@[blueprint "lem:topk-omission-le-affine"
  (statement := /-- \emph{Integration of a pointwise bound.} Let $(\mu,q,\pi)$ be a
    decision model, $K,K'$ measurable lists, $\Delta$ a measurable function and
    $u,c_0,c_1,c_2\in\mathbb R$. If for all $s$
    \[
      q(K'(s)^c\mid s)-q(K(s)^c\mid s)
        \le c_0+c_1\,\mathrm{KL}(q(\cdot\mid s)\|\pi(\cdot\mid s))
          +c_2\,\mathbf 1\{\Delta(s)\le u\},
    \]
    then
    $\mathbb P(A\notin K'(S))\le\mathbb P(A\notin K(S))+c_0+c_1\,e(\pi)
      +c_2\,\mu(\Delta\le u)$. -/)]
theorem omissionProb_le_affine [IsProbabilityMeasure μ] (hM : IsDecisionModel μ q π)
    (hTQm : MeasurableList TQ) (hTPm : MeasurableList TP) {Δ : S → ℝ} (hΔ : Measurable Δ)
    {u c₀ c₁ c₂ : ℝ}
    (h : ∀ s, massOutside (q s) (TP s) - massOutside (q s) (TQ s)
      ≤ c₀ + c₁ * klFin (q s) (π s) + c₂ * (if Δ s ≤ u then 1 else 0)) :
    omissionProb μ q TP ≤ omissionProb μ q TQ
      + (c₀ + c₁ * imitationError μ q π + c₂ * μ.real {s | Δ s ≤ u}) := by
  unfold imitationError
  /-- Step 1: the indicator of $\{\Delta\le u\}$ is integrable with integral
  $\mu(\Delta\le u)$. -/
  have hE : MeasurableSet {s | Δ s ≤ u} := measurableSet_le hΔ measurable_const
  have hind : (fun s => if Δ s ≤ u then (1 : ℝ) else 0)
      = Set.indicator {s | Δ s ≤ u} (fun _ => (1 : ℝ)) := by
    funext s
    by_cases hs : Δ s ≤ u
    · rw [ite_eq_left hs, Set.indicator_of_mem (show s ∈ {s | Δ s ≤ u} from hs)]
    · rw [ite_eq_right hs, Set.indicator_of_notMem (show s ∉ {s | Δ s ≤ u} from hs)]
  have hiI : Integrable (fun s => if Δ s ≤ u then (1 : ℝ) else 0) μ := by
    rw [hind]
    exact (integrable_const (1 : ℝ)).indicator hE
  have hiV : ∫ s, (if Δ s ≤ u then (1 : ℝ) else 0) ∂μ = μ.real {s | Δ s ≤ u} := by
    rw [hind, integral_indicator_const _ hE, smul_eq_mul, mul_one]
  /-- Step 2: the right-hand side of the pointwise bound is integrable, with integral
  $c_0+c_1\,e(\pi)+c_2\,\mu(\Delta\le u)$ ($\mu$ is a probability measure and the
  Kullback--Leibler divergence is integrable). -/
  have h01 : Integrable (fun s => c₀ + c₁ * klFin (q s) (π s)) μ :=
    (integrable_const c₀).add (hM.kl_int.const_mul c₁)
  have hF : Integrable
      (fun s => c₀ + c₁ * klFin (q s) (π s) + c₂ * (if Δ s ≤ u then 1 else 0)) μ :=
    h01.add (hiI.const_mul c₂)
  have hFV : ∫ s, (c₀ + c₁ * klFin (q s) (π s) + c₂ * (if Δ s ≤ u then 1 else 0)) ∂μ
      = c₀ + c₁ * ∫ s, klFin (q s) (π s) ∂μ + c₂ * μ.real {s | Δ s ≤ u} := by
    rw [integral_add h01 (hiI.const_mul c₂),
      integral_add (integrable_const c₀) (hM.kl_int.const_mul c₁), integral_const_mul,
      integral_const_mul, hiV, integral_const, probReal_univ, one_smul]
  /-- Step 3: integrate the pointwise bound. -/
  rw [← hFV]
  exact omissionProb_le_add_integral hM.q_pmf hM.q_meas hTQm hTPm hF h

@[blueprint "lem:topk-imitation-error-nonneg"
  (statement := /-- The imitation error of a decision model is nonnegative: $e(\pi)\ge 0$. -/)]
theorem imitationError_nonneg (hM : IsDecisionModel μ q π) : 0 ≤ imitationError μ q π :=
  integral_nonneg fun s => klFin_nonneg (hM.q_pmf s) (hM.π_pmf s) (hM.ac s)

@[blueprint "thm:topk-nomargin"
  (statement := /-- \emph{Top-$k$ omission bound without a margin condition.} For every
    decision model $(\mu,q,\pi)$ and all top-$k$ lists $T_k(q)$, $T_k(\pi)$,
    \[
      \mathbb P\bigl(A\notin T_k(\pi(\cdot\mid S))\bigr)\le\eta+\sqrt{2\,e(\pi)} .
    \] -/)]
theorem topk_omission_sqrt [IsProbabilityMeasure μ] (hM : IsDecisionModel μ q π)
    (hTQ : ∀ s, IsTopK (q s) k (TQ s)) (hTP : ∀ s, IsTopK (π s) k (TP s))
    (hTQm : MeasurableList TQ) (hTPm : MeasurableList TP) :
    omissionProb μ q TP ≤ omissionProb μ q TQ + Real.sqrt (2 * imitationError μ q π) := by
  have he0 := imitationError_nonneg hM
  /-- Step 1: pointwise, by the excess bound and Pinsker's inequality,
  $q(T_k(\pi)^c\mid s)-q(T_k(q)^c\mid s)\le\|q-\pi\|_1\le\frac t2+\frac1t
  \mathrm{KL}(q\|\pi)$ for every $t>0$; integrating,
  $\mathbb P(A\notin T_k(\pi))\le\eta+\frac t2+\frac{e(\pi)}t$. -/
  have key : ∀ t : ℝ, 0 < t → omissionProb μ q TP
      ≤ omissionProb μ q TQ + (t / 2 + 1 / t * imitationError μ q π) := by
    intro t ht
    have h := omissionProb_le_affine (u := 0) (c₀ := t / 2) (c₁ := 1 / t) (c₂ := 0) hM hTQm
      hTPm (measurable_const : Measurable fun _ : S => (0 : ℝ)) fun s => by
        rw [zero_mul, add_zero]
        exact excess_le_half_add_klFin_div (hM.q_pmf s) (hM.π_pmf s) (hM.ac s) (hTQ s)
          (hTP s) ht
    rw [zero_mul, add_zero] at h
    exact h
  generalize imitationError μ q π = e at key he0 ⊢
  rcases he0.eq_or_lt with he | he
  · /-- Step 2 (case $e(\pi)=0$): the bound $\eta+t/2$ for all $t>0$ gives the claim. -/
    subst he
    rw [mul_zero, Real.sqrt_zero, add_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (2 * ε) (by positivity)
    rw [mul_zero, add_zero] at h
    linarith
  · /-- Step 3 (case $e(\pi)>0$): choose $t=\sqrt{2e(\pi)}$, for which
    $\frac t2+\frac{e(\pi)}t=\sqrt{2e(\pi)}$. -/
    have hs : 0 < Real.sqrt (2 * e) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (2 * e) * Real.sqrt (2 * e) = 2 * e :=
      Real.mul_self_sqrt (by positivity)
    have h := key _ hs
    generalize Real.sqrt (2 * e) = r at hs hsq h ⊢
    have he2 : e = r * r / 2 := by linarith
    have hr : 1 / r * e = r / 2 := by
      rw [he2, one_div, ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    linarith

@[blueprint "lem:kl-topk"
  (statement := /-- \emph{Top-$k$ omission bound} (the paper's lemma). Under the margin
    condition with constants $C,\beta>0$, for every student $\pi$ with finite $e(\pi)$,
    \[
      \mathbb P\bigl(A\notin T_k(\pi(\cdot\mid S))\bigr)
        \le\eta+c(C,\beta)\,e(\pi)^{\beta/(\beta+2)} .
    \] -/)]
theorem topk_omission_margin [IsProbabilityMeasure μ] (hM : IsDecisionModel μ q π)
    (hTQ : ∀ s, IsTopK (q s) k (TQ s)) (hTP : ∀ s, IsTopK (π s) k (TP s))
    (hTQm : MeasurableList TQ) (hTPm : MeasurableList TP) {Δ : S → ℝ} {C β : ℝ}
    (hmargin : MarginCond μ q TQ Δ C β) :
    omissionProb μ q TP
      ≤ omissionProb μ q TQ + cMargin C β * imitationError μ q π ^ (β / (β + 2)) := by
  have he0 := imitationError_nonneg hM
  have hC := hmargin.C_pos
  have hβ := hmargin.β_pos
  /-- Step 1: for every $u>0$, pointwise
  $q(T_k(\pi)^c\mid s)-q(T_k(q)^c\mid s)\le\mathbf 1\{T_k(q)\ne T_k(\pi)\}
  \le\mathbf 1\{\Delta_k(s)\le u\}+\mathbf 1\{\|q-\pi\|_1>u\}
  \le\mathbf 1\{\Delta_k(s)\le u\}+\frac{2}{u^2}\mathrm{KL}(q\|\pi)$ (if the lists
  differ then $\Delta_k(s)\le\|q-\pi\|_1$; Pinsker and Markov). Integrating and using the
  margin condition, $\mathbb P(A\notin T_k(\pi))\le\eta+C u^{\beta}+2e(\pi)/u^2$. -/
  have key : ∀ u : ℝ, 0 < u → omissionProb μ q TP
      ≤ omissionProb μ q TQ + (C * u ^ β + 2 * imitationError μ q π / u ^ 2) := by
    intro u hu
    have h1 := omissionProb_le_affine (u := u) (c₀ := 0) (c₁ := 2 / u ^ 2) (c₂ := 1) hM hTQm
      hTPm hmargin.meas fun s => by
        have h := excess_le_ind_add_klFin (hM.q_pmf s) (hM.π_pmf s) (hM.ac s) (hTQ s)
          (hTP s) (hmargin.gap s) hu
        linarith
    have h2 := hmargin.tail u hu
    have h3 : 2 / u ^ 2 * imitationError μ q π = 2 * imitationError μ q π / u ^ 2 := by ring
    linarith
  generalize imitationError μ q π = e at key he0 ⊢
  rcases he0.eq_or_lt with he | he
  · /-- Step 2 (case $e(\pi)=0$): then $\mathbb P(A\notin T_k(\pi))\le\eta+C u^\beta$
    for all $u>0$; let $u\to 0$ (take $u=(\varepsilon/C)^{1/\beta}$). -/
    subst he
    rw [Real.zero_rpow (by positivity : β / (β + 2) ≠ 0), mul_zero, add_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hu : 0 < (ε / C) ^ (1 / β) := Real.rpow_pos_of_pos (by positivity) _
    have h := key _ hu
    have hpow : ((ε / C) ^ (1 / β)) ^ β = ε / C := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
    have h1 : C * (ε / C) = ε := by field_simp
    rw [hpow, h1, mul_zero, zero_div, add_zero] at h
    exact h
  · /-- Step 3 (case $e(\pi)>0$): choose $u=(4e(\pi)/(\beta C))^{1/(\beta+2)}$, for which
    $C u^\beta+2e(\pi)/u^2=c(C,\beta)\,e(\pi)^{\beta/(\beta+2)}$. -/
    obtain ⟨u, hu, huv⟩ := exists_margin_opt hC hβ he
    have h := key u hu
    linarith

@[blueprint "thm:topk-margin-sharp"
  (statement := /-- \emph{Top-$k$ omission bound with the sharp exponent.} Under the margin
    condition with constants $C,\beta>0$,
    \[
      \mathbb P\bigl(A\notin T_k(\pi(\cdot\mid S))\bigr)
        \le\eta+c'(C,\beta)\,e(\pi)^{(\beta+1)/(\beta+2)} .
    \]
    The exponent $(\beta+1)/(\beta+2)\in(\tfrac12,1)$ exceeds the exponent $\beta/(\beta+2)$ of
    the paper's lemma by $1/(\beta+2)$. -/)]
theorem topk_omission_margin_sharp [IsProbabilityMeasure μ] (hM : IsDecisionModel μ q π)
    (hTQ : ∀ s, IsTopK (q s) k (TQ s)) (hTP : ∀ s, IsTopK (π s) k (TP s))
    (hTQm : MeasurableList TQ) (hTPm : MeasurableList TP) {Δ : S → ℝ} {C β : ℝ}
    (hmargin : MarginCond μ q TQ Δ C β) :
    omissionProb μ q TP
      ≤ omissionProb μ q TQ
        + cMarginSharp C β * imitationError μ q π ^ ((β + 1) / (β + 2)) := by
  have he0 := imitationError_nonneg hM
  have hC := hmargin.C_pos
  have hβ := hmargin.β_pos
  /-- Step 1: with $\ell:=\|q-\pi\|_1$, pointwise for all $t,u>0$
  $q(T_k(\pi)^c\mid s)-q(T_k(q)^c\mid s)\le\ell\,\mathbf 1\{\Delta_k(s)\le\ell\}
  \le\ell\,\mathbf 1\{\Delta_k(s)\le u\}+\frac{\ell^2}{u}
  \le\frac t2\ell^2+\frac1{2t}\mathbf 1\{\Delta_k(s)\le u\}+\frac{\ell^2}{u}$, and
  $\ell^2\le 2\,\mathrm{KL}(q\|\pi)$. Integrating and using the margin condition,
  $\mathbb P(A\notin T_k(\pi))\le\eta+(t+\frac2u)e(\pi)+\frac{C u^\beta}{2t}$.
  (Optimizing over $t$ is the Cauchy--Schwarz inequality
  $\mathbb E[\ell\,\mathbf 1\{\Delta_k\le u\}]\le\sqrt{2e(\pi)\,C u^\beta}$.) -/
  have key : ∀ t u : ℝ, 0 < t → 0 < u → omissionProb μ q TP
      ≤ omissionProb μ q TQ
        + ((t + 2 / u) * imitationError μ q π + C * u ^ β / (2 * t)) := by
    intro t u ht hu
    have h1 := omissionProb_le_affine (u := u) (c₀ := 0) (c₁ := t + 2 / u)
      (c₂ := 1 / (2 * t)) hM hTQm hTPm hmargin.meas fun s => by
        have h := excess_le_sharp (hM.q_pmf s) (hM.π_pmf s) (hM.ac s) (hTQ s) (hTP s)
          (hmargin.gap s) ht hu
        linarith
    have h2 := hmargin.tail u hu
    have h3 : 1 / (2 * t) * μ.real {s | Δ s ≤ u} ≤ 1 / (2 * t) * (C * u ^ β) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 1 / (2 * t) * (C * u ^ β) = C * u ^ β / (2 * t) := by ring
    linarith
  generalize imitationError μ q π = e at key he0 ⊢
  rcases he0.eq_or_lt with he | he
  · /-- Step 2 (case $e(\pi)=0$): then $\mathbb P(A\notin T_k(\pi))\le\eta+C/(2t)$ for
    all $t>0$ (take $u=1$); let $t\to\infty$. -/
    subst he
    rw [Real.zero_rpow (by positivity : (β + 1) / (β + 2) ≠ 0), mul_zero, add_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (C / (2 * ε)) 1 (by positivity) one_pos
    have h1 : C * (1 : ℝ) ^ β / (2 * (C / (2 * ε))) = ε := by
      rw [Real.one_rpow, mul_one]
      field_simp
    rw [mul_zero, zero_add, h1] at h
    exact h
  · /-- Step 3 (case $e(\pi)>0$): choose $u=(8e(\pi)/(\beta^2C))^{1/(\beta+2)}$ and
    $t=\sqrt{C u^\beta/(2e(\pi))}$, for which
    $(t+\frac2u)e(\pi)+\frac{C u^\beta}{2t}=c'(C,\beta)\,e(\pi)^{(\beta+1)/(\beta+2)}$. -/
    obtain ⟨t, ht, u, hu, htu⟩ := exists_margin_sharp_opt hC hβ he
    have h := key t u ht hu
    linarith

@[blueprint "thm:topk-logloss"
  (statement := /-- \emph{Top-$k$ omission bound from the log-loss.} For every decision model
    and all top-$k$ lists of the student,
    \[
      \mathbb P\bigl(A\notin T_k(\pi(\cdot\mid S))\bigr)\,\log(k+1)\le R(\pi)=\bar H+e(\pi),
    \]
    provided $s\mapsto H(q(\cdot\mid s))$ is integrable. No margin condition is needed, and
    the dependence on the list size $k$ is explicit. -/)]
theorem topk_omission_logloss [IsProbabilityMeasure μ] (hM : IsDecisionModel μ q π)
    (hTP : ∀ s, IsTopK (π s) k (TP s)) (hTPm : MeasurableList TP)
    (hent : Integrable (fun s => entFin (q s)) μ) :
    omissionProb μ q TP * Real.log ((k : ℝ) + 1) ≤ logLossRisk μ q π ∧
      logLossRisk μ q π = teacherEntropy μ q + imitationError μ q π := by
  /-- Step 1: pointwise $\mathrm{CE}(q,\pi)=H(q)+\mathrm{KL}(q\|\pi)$, so the cross
  entropy is integrable and $R(\pi)=\bar H+e(\pi)$. -/
  have hce : ∀ s, ceFin (q s) (π s) = entFin (q s) + klFin (q s) (π s) := fun s =>
    ceFin_eq_entFin_add_klFin (hM.q_pmf s) (hM.π_pmf s) (hM.ac s)
  have hsum : Integrable (fun s => entFin (q s) + klFin (q s) (π s)) μ := hent.add hM.kl_int
  have hceI : Integrable (fun s => ceFin (q s) (π s)) μ := by
    have hfun : (fun s => ceFin (q s) (π s)) = fun s => entFin (q s) + klFin (q s) (π s) :=
      funext hce
    rw [hfun]
    exact hsum
  have hdecomp : logLossRisk μ q π = teacherEntropy μ q + imitationError μ q π := by
    unfold logLossRisk teacherEntropy imitationError
    rw [← integral_add hent hM.kl_int]
    exact integral_congr_ae (ae_of_all _ hce)
  refine ⟨?_, hdecomp⟩
  /-- Step 2: pointwise $q(T_k(\pi)^c\mid s)\,\log(k+1)\le\mathrm{CE}(q,\pi)$, because
  an action outside the student's top-$k$ list has student probability at most $1/(k+1)$;
  integrate. -/
  have hP : Integrable (fun s => massOutside (q s) (TP s)) μ :=
    integrable_massOutside hM.q_pmf hM.q_meas hTPm
  calc omissionProb μ q TP * Real.log ((k : ℝ) + 1)
      = ∫ s, massOutside (q s) (TP s) * Real.log ((k : ℝ) + 1) ∂μ :=
        (integral_mul_const _ _).symm
    _ ≤ ∫ s, ceFin (q s) (π s) ∂μ :=
        integral_mono (hP.mul_const _) hceI fun s =>
          massOutside_mul_log_le_ceFin (hM.q_pmf s) (hM.π_pmf s) (hM.ac s) (hTP s)

@[blueprint "thm:topk-deterministic"
  (statement := /-- \emph{Deterministic teacher.} If the teacher is deterministic,
    $q(a^*(s)\mid s)=1$, then $\eta=0$ for every $k\ge 1$ and
    \[
      \mathbb P\bigl(a^*(S)\notin T_k(\pi(\cdot\mid S))\bigr)\,\log(k+1)\le e(\pi),
    \]
    so the omission probability is linear in the imitation error. -/)]
theorem topk_omission_deterministic [IsProbabilityMeasure μ] (hM : IsDecisionModel μ q π)
    (hTP : ∀ s, IsTopK (π s) k (TP s)) (hTPm : MeasurableList TP) {astar : S → A}
    (hdet : ∀ s, q s (astar s) = 1) :
    omissionProb μ q TP * Real.log ((k : ℝ) + 1) ≤ imitationError μ q π := by
  /-- Step 1: a deterministic teacher has entropy $H(q(\cdot\mid s))=0$ at every state,
  hence $\bar H=0$. -/
  have hent0 : ∀ s, entFin (q s) = 0 := fun s =>
    entFin_eq_zero_of_eq_one (hM.q_pmf s) (hdet s)
  have hfun : (fun s => entFin (q s)) = fun _ => (0 : ℝ) := funext hent0
  have hent : Integrable (fun s => entFin (q s)) μ := by
    rw [hfun]
    exact integrable_const 0
  have hH : teacherEntropy μ q = 0 := by
    unfold teacherEntropy
    rw [hfun, integral_zero]
  /-- Step 2: apply the log-loss bound: the left-hand side is at most
  $R(\pi)=\bar H+e(\pi)=e(\pi)$. -/
  obtain ⟨h1, h2⟩ := topk_omission_logloss hM hTP hTPm hent
  rw [h2, hH, zero_add] at h1
  exact h1

end Integrated

end LeanStatProve.Hier
