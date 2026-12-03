import LeanStatProve.Hier.Learning

/-!
# Learning rates of ERM for classes with a finite sup-norm cover

The paper states the geometric learning rates (`thm:flat-geom-neurips`,
`prop:geom-random-denom`, under `ass:geometry`) for classes of Lipschitz policies on a compact
state space of doubling dimension `d`, with `O(·)` notation and a sketched chaining proof.
This file proves an explicit single-scale version, with all constants.

* `uniform_deviation_cover`: a uniform deviation bound for an arbitrary (possibly infinite)
  class of losses that has a finite improper cover in the sup norm: Hoeffding and a union
  bound over the centers of the cover.
* `erm_risk_le_cover`, `erm_excess_risk_le_cover`: the resulting bound for every approximate
  empirical risk minimizer over the class.
* `exists_measurable_net_index`, `exists_lipschitz_cover`: a pseudometric space with a
  `ρ`-net of size `M` carries, for every `k ≥ 1`, a family of `(k + 1) ^ M` measurable
  piecewise constant functions that covers the `L`-Lipschitz functions with values in
  `[0, b]` up to `L * ρ + b / k` in the sup norm.
* `erm_excess_risk_le_lipschitz`: the learning rate of ERM for losses that are Lipschitz
  functions of a represented state, in terms of the size of a `ρ`-net of the state space.

As in `LeanStatProve.Hier.Learning`, the bad events are sets of samples defined by an
existential quantifier over the hypotheses; they need not be measurable, and their outer
measure is bounded by inclusion in a measurable event of the finite class of centers.
-/

open MeasureTheory ProbabilityTheory Set

namespace LeanStatProve.Hier

/-! ## Uniform deviations and ERM for a class with a finite cover -/

section Cover

variable {Ω : Type*} [MeasurableSpace Ω] {H : Type*} {C : Type*} [Fintype C]

@[blueprint "thm:uniform-deviation-cover"
  (statement := /-- \emph{Uniform deviation from a finite cover.} Let $(\Omega,P)$ be a
    probability space, $\mathcal H$ an arbitrary (possibly infinite) set and
    $\ell_h:\Omega\to\mathbb R$ ($h\in\mathcal H$) measurable losses. Let
    $c_1,\dots,c_K:\Omega\to\mathbb R$ be measurable functions with values in $[0,b]$ almost
    surely, $b>0$, that cover the losses up to $\varepsilon$ in the sup norm: for every $h$
    there is $k$ with $\sup_{x\in\Omega}|\ell_h(x)-c_k(x)|\le\varepsilon$ (an improper
    cover: the centers need not be losses of the class). Let $Z_1,\dots,Z_N$ be i.i.d.\ from
    $P$. Then for every $t\ge 0$,
    \[
      \mathbb P^*\Bigl(\exists h\in\mathcal H:\
        \Bigl|\frac1N\sum_{n=1}^N\ell_h(Z_n)-\mathbb E\,\ell_h(Z)\Bigr|>t+2\varepsilon\Bigr)
      \le 2K\exp\Bigl(-\frac{2Nt^2}{b^2}\Bigr),
    \]
    where $\mathbb P^*$ is the outer probability (the event need not be measurable). -/)]
theorem uniform_deviation_cover (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} {b : ℝ}
    (hb : 0 < b) {ℓ : H → Ω → ℝ} (hℓm : ∀ h, AEMeasurable (ℓ h) P) {c : C → Ω → ℝ}
    (hcm : ∀ k, AEMeasurable (c k) P) (hc : ∀ k, ∀ᵐ x ∂P, c k x ∈ Icc (0 : ℝ) b) {ε : ℝ}
    (hcov : ∀ h, ∃ k, ∀ x, |ℓ h x - c k x| ≤ ε) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ h, t + 2 * ε < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|}
      ≤ 2 * Fintype.card C * Real.exp (-2 * N * t ^ 2 / b ^ 2) := by
  /-- It suffices to show that the event is contained in the event
  $\{\exists k:\ |\frac1N\sum_n c_k(Z_n)-\mathbb E\,c_k(Z)|>t\}$ of the uniform deviation
  bound for the finite class of centers. Fix a sample and $h$ with
  $|\frac1N\sum_n\ell_h(Z_n)-\mathbb E\,\ell_h(Z)|>t+2\varepsilon$, and let $c_k$ be a center
  with $\sup_x|\ell_h(x)-c_k(x)|\le\varepsilon$. -/
  refine (measureReal_mono ?_).trans (uniform_deviation_finite P hb hcm hc ht)
  rintro ω ⟨h, hlt⟩
  obtain ⟨k, hk⟩ := hcov h
  refine ⟨k, ?_⟩
  have hε : 0 ≤ ε := by
    obtain ⟨x⟩ := P.nonempty_of_neZero
    exact (abs_nonneg _).trans (hk x)
  /-- Step 1 (empirical means). $|\frac1N\sum_n\ell_h(Z_n)-\frac1N\sum_n c_k(Z_n)|
  \le\frac1N\sum_n|\ell_h(Z_n)-c_k(Z_n)|\le\varepsilon$. -/
  have hemp : |(∑ n, ℓ h (ω n)) / (N : ℝ) - (∑ n, c k (ω n)) / (N : ℝ)| ≤ ε := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg N) hε ?_
    calc |∑ n, (ℓ h (ω n) - c k (ω n))|
        ≤ ∑ n, |ℓ h (ω n) - c k (ω n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n : Fin N, ε := Finset.sum_le_sum fun n _ => hk (ω n)
      _ = ε * N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  /-- Step 2 (means). $c_k$ is integrable, and so is $\ell_h$, which is measurable with
  values in $[-\varepsilon,b+\varepsilon]$ almost surely. Hence
  $|\mathbb E\,\ell_h(Z)-\mathbb E\,c_k(Z)|\le\mathbb E|\ell_h(Z)-c_k(Z)|\le\varepsilon$. -/
  have hci : Integrable (c k) P := Integrable.of_mem_Icc 0 b (hcm k) (hc k)
  have hℓi : Integrable (ℓ h) P := by
    refine Integrable.of_mem_Icc (-ε) (b + ε) (hℓm h) ?_
    filter_upwards [hc k] with x hx
    have h1 := abs_le.1 (hk x)
    exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩
  have hint : |∫ x, ℓ h x ∂P - ∫ x, c k x ∂P| ≤ ε := by
    rw [← integral_sub hℓi hci]
    calc |∫ x, (ℓ h x - c k x) ∂P|
        ≤ ∫ x, |ℓ h x - c k x| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _x, ε ∂P := integral_mono (hℓi.sub hci).abs (integrable_const ε) hk
      _ = ε := by simp
  /-- Step 3 (triangle inequality). By Steps 1 and 2,
  $|\frac1N\sum_n\ell_h(Z_n)-\mathbb E\,\ell_h(Z)|
  \le|\frac1N\sum_n c_k(Z_n)-\mathbb E\,c_k(Z)|+2\varepsilon$, so the deviation of $c_k$
  exceeds $t$. -/
  change t < |(∑ n, c k (ω n)) / (N : ℝ) - ∫ x, c k x ∂P|
  by_contra hnot
  have h1 := abs_le.1 hemp
  have h2 := abs_le.1 hint
  have h3 := abs_le.1 (not_lt.1 hnot)
  have h4 : |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P| ≤ t + 2 * ε :=
    abs_le.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩
  exact absurd hlt (not_lt.2 h4)

@[blueprint "lem:erm-cover"
  (statement := /-- \emph{ERM on the good event.} Let $\ell_h:\Omega\to\mathbb R$
    ($h\in\mathcal H$) be arbitrary losses, $R(h):=\mathbb E\,\ell_h(Z)$ and
    $\widehat R_N(h):=\frac1N\sum_{n=1}^N\ell_h(z_n)$ for a sample $z_1,\dots,z_N$. If the
    sample is not in the event of the uniform deviation bound from a finite cover, i.e.\
    $|\widehat R_N(h)-R(h)|\le t+2\varepsilon$ for all $h$, then every $\xi$-approximate
    minimizer $\hat h$ of $\widehat R_N$ satisfies
    \[
      R(\hat h)\le R(h)+2(t+2\varepsilon)+\xi\qquad\text{for all }h\in\mathcal H .
    \] -/)]
theorem erm_risk_le_cover (P : Measure Ω) {N : ℕ} {ℓ : H → Ω → ℝ} {t ε ξ : ℝ}
    {ω : Fin N → Ω}
    (hω : ω ∉ {ω : Fin N → Ω |
      ∃ h, t + 2 * ε < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|})
    {hhat : H}
    (hmin : ∀ h, (∑ n, ℓ hhat (ω n)) / (N : ℝ) ≤ (∑ n, ℓ h (ω n)) / (N : ℝ) + ξ) (h : H) :
    ∫ x, ℓ hhat x ∂P ≤ ∫ x, ℓ h x ∂P + 2 * (t + 2 * ε) + ξ := by
  /-- This is the ERM inequality with the deviation bound $t+2\varepsilon$. -/
  have hdev : ∀ h, |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P| ≤ t + 2 * ε := fun h => by
    by_contra hh
    exact hω ⟨h, not_le.1 hh⟩
  exact erm_risk_le (R := fun h => ∫ x, ℓ h x ∂P)
    (Rhat := fun h => (∑ n, ℓ h (ω n)) / (N : ℝ)) hdev hmin h

@[blueprint "lem:confidence-radius"
  (statement := /-- \emph{The confidence radius of Hoeffding's inequality with a union
    bound.} Let $N\ge 1$, $b>0$, $\alpha>0$ and $K\ge\alpha/2$ be real numbers ($N$ an
    integer), and $t:=b\sqrt{\log(2K/\alpha)/(2N)}$. Then
    \[
      2K\exp\Bigl(-\frac{2Nt^2}{b^2}\Bigr)=\alpha .
    \] -/)]
theorem two_mul_mul_exp_sqrt_log_eq {K : ℝ} {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 < b)
    {α : ℝ} (hα : 0 < α) (hK : α ≤ 2 * K) :
    2 * K * Real.exp
        (-2 * N * (b * Real.sqrt (Real.log (2 * K / α) / (2 * N))) ^ 2 / b ^ 2) = α := by
  /-- Since $2K/\alpha\ge 1$, the logarithm is nonnegative, so
  $t^2=b^2\log(2K/\alpha)/(2N)$ and
  $2Ke^{-2Nt^2/b^2}=2K\cdot\alpha/(2K)=\alpha$. -/
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hK0 : 0 < K := by linarith
  have hx : 1 ≤ 2 * K / α := by
    rw [le_div_iff₀ hα]
    linarith
  have hxpos : 0 < 2 * K / α := lt_of_lt_of_le one_pos hx
  have hlog : 0 ≤ Real.log (2 * K / α) := Real.log_nonneg hx
  have hsq : (b * Real.sqrt (Real.log (2 * K / α) / (2 * N))) ^ 2
      = b ^ 2 * (Real.log (2 * K / α) / (2 * N)) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog (by positivity))]
  have hneg : -2 * (N : ℝ) * (b * Real.sqrt (Real.log (2 * K / α) / (2 * N))) ^ 2 / b ^ 2
      = -Real.log (2 * K / α) := by
    rw [hsq]
    field_simp
  rw [hneg, Real.exp_neg, Real.exp_log hxpos, inv_div]
  field_simp

@[blueprint "thm:erm-cover"
  (statement := /-- \emph{Learning rate of ERM over a class with a finite cover.} In the
    setting of the uniform deviation bound from a finite cover (an arbitrary class of
    measurable losses $\ell_h$, covered up to $\varepsilon$ in the sup norm by $K$
    measurable functions with values in $[0,b]$), let $N\ge 1$, $\alpha>0$,
    $R(h):=\mathbb E\,\ell_h(Z)$, $\widehat R_N(h):=\frac1N\sum_{n=1}^N\ell_h(Z_n)$ and
    \[
      t_N:=b\sqrt{\frac{\log(2K/\alpha)}{2N}} .
    \]
    Then with (inner) probability at least $1-\alpha$ over the sample, for every $\xi$ and
    every $\xi$-approximate minimizer $\hat h$ of $\widehat R_N$ over $\mathcal H$,
    \[
      R(\hat h)\le\inf_{h\in\mathcal H}R(h)+2(t_N+2\varepsilon)+\xi .
    \]
    The class may be infinite and no measurable selection of $\hat h$ is needed: the
    exceptional event is contained in the event of the uniform deviation bound. -/)]
theorem erm_excess_risk_le_cover (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ}
    (hN : 0 < N) {b : ℝ} (hb : 0 < b) {ℓ : H → Ω → ℝ} (hℓm : ∀ h, AEMeasurable (ℓ h) P)
    {c : C → Ω → ℝ} (hcm : ∀ k, AEMeasurable (c k) P)
    (hc : ∀ k, ∀ᵐ x ∂P, c k x ∈ Icc (0 : ℝ) b) {ε : ℝ}
    (hcov : ∀ h, ∃ k, ∀ x, |ℓ h x - c k x| ≤ ε) {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ (ξ : ℝ) (hhat : H),
          (∀ h, (∑ n, ℓ hhat (ω n)) / (N : ℝ) ≤ (∑ n, ℓ h (ω n)) / (N : ℝ) + ξ) ∧
          ∃ h, ∫ x, ℓ h x ∂P
              + 2 * (b * Real.sqrt (Real.log (2 * Fintype.card C / α) / (2 * N)) + 2 * ε)
              + ξ
            < ∫ x, ℓ hhat x ∂P}
      ≤ α := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ,
      t = b * Real.sqrt (Real.log (2 * Fintype.card C / α) / (2 * N)) := ⟨_, rfl⟩
  rw [← ht]
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact mul_nonneg hb.le (Real.sqrt_nonneg _)
  /-- Step 1 (deterministic). By the ERM inequality on the good event, the exceptional event
  is contained in $\{\exists h:\ |\widehat R_N(h)-R(h)|>t_N+2\varepsilon\}$. -/
  have hsub : {ω : Fin N → Ω | ∃ (ξ : ℝ) (hhat : H),
        (∀ h, (∑ n, ℓ hhat (ω n)) / (N : ℝ) ≤ (∑ n, ℓ h (ω n)) / (N : ℝ) + ξ) ∧
        ∃ h, ∫ x, ℓ h x ∂P + 2 * (t + 2 * ε) + ξ < ∫ x, ℓ hhat x ∂P}
      ⊆ {ω | ∃ h, t + 2 * ε < |(∑ n, ℓ h (ω n)) / (N : ℝ) - ∫ x, ℓ h x ∂P|} := by
    rintro ω ⟨ξ, hhat, hmin, h0, hlt⟩
    by_contra hnot
    exact absurd (erm_risk_le_cover P hnot hmin h0) (not_le.2 hlt)
  /-- Step 2 (uniform deviation). By the uniform deviation bound from the cover, the latter
  event has outer probability at most $2Ke^{-2Nt_N^2/b^2}$. -/
  have hle : (Measure.pi fun _ : Fin N => P).real
      {ω | ∃ (ξ : ℝ) (hhat : H),
        (∀ h, (∑ n, ℓ hhat (ω n)) / (N : ℝ) ≤ (∑ n, ℓ h (ω n)) / (N : ℝ) + ξ) ∧
        ∃ h, ∫ x, ℓ h x ∂P + 2 * (t + 2 * ε) + ξ < ∫ x, ℓ hhat x ∂P}
      ≤ 2 * Fintype.card C * Real.exp (-2 * N * t ^ 2 / b ^ 2) :=
    (measureReal_mono hsub).trans (uniform_deviation_cover P hb hℓm hcm hc hcov ht0)
  /-- Step 3 (the choice of $t_N$). If $\alpha\ge 1$ or $K=0$ there is nothing to prove.
  Otherwise $\alpha<1\le 2K$ and $2Ke^{-2Nt_N^2/b^2}=\alpha$ by the lemma on the confidence
  radius. -/
  rcases le_or_gt 1 α with h1 | h1
  · exact measureReal_le_one.trans h1
  rcases isEmpty_or_nonempty C with hC | hC
  · refine hle.trans ?_
    rw [Fintype.card_eq_zero]
    simpa using hα.le
  have hcard : (1 : ℝ) ≤ Fintype.card C := by
    exact_mod_cast Fintype.card_pos (α := C)
  refine hle.trans (le_of_eq ?_)
  rw [ht]
  exact two_mul_mul_exp_sqrt_log_eq hN hb hα (by linarith)

end Cover

/-! ## A cover of the Lipschitz functions from a net of the domain -/

section Lipschitz

variable {S : Type*} [PseudoMetricSpace S]

@[blueprint "lem:measurable-net-index"
  (statement := /-- \emph{Measurable nearest-center map.} Let $S$ be a pseudometric space
    with a $\sigma$-algebra that contains the open sets, and let $z_1,\dots,z_M\in S$ be a
    $\rho$-net: every $s\in S$ has some $i$ with $d(s,z_i)\le\rho$. Then there is a
    measurable map $\iota:S\to\{1,\dots,M\}$ with $d(s,z_{\iota(s)})\le\rho$ for all $s$,
    namely $\iota(s):=\min\{i:\ d(s,z_i)\le\rho\}$. -/)]
theorem exists_measurable_net_index [MeasurableSpace S] [OpensMeasurableSpace S] {M : ℕ}
    {z : Fin M → S} {ρ : ℝ} (hz : ∀ s, ∃ i, dist s (z i) ≤ ρ) :
    ∃ ι : S → Fin M, Measurable ι ∧ ∀ s, dist s (z (ι s)) ≤ ρ := by
  classical
  /-- Let $\iota(s)$ be the least index $i$ with $d(s,z_i)\le\rho$. The sets
  $\{s:\ d(s,z_i)\le\rho\}$ are closed balls, hence measurable, and
  $\{\iota=i\}=\{s:\ d(s,z_i)\le\rho\}\setminus\bigcup_{j<i}\{s:\ d(s,z_j)\le\rho\}$ is
  measurable for every $i$; as the index set is finite, $\iota$ is measurable. -/
  have hp : ∀ s, ∃ n, ∃ h : n < M, dist s (z ⟨n, h⟩) ≤ ρ := fun s => by
    obtain ⟨i, hi⟩ := hz s
    exact ⟨i, i.isLt, hi⟩
  have hm : ∀ n, MeasurableSet {s | ∃ h : n < M, dist s (z ⟨n, h⟩) ≤ ρ} := fun n => by
    by_cases h : n < M
    · have he : {s | ∃ h : n < M, dist s (z ⟨n, h⟩) ≤ ρ}
          = Metric.closedBall (z ⟨n, h⟩) ρ := by
        ext s
        exact ⟨fun ⟨_, hs⟩ => hs, fun hs => ⟨h, hs⟩⟩
      rw [he]
      exact measurableSet_closedBall
    · have he : {s | ∃ h : n < M, dist s (z ⟨n, h⟩) ≤ ρ} = ∅ := by
        ext s
        exact ⟨fun ⟨h', _⟩ => h h', fun hs => hs.elim⟩
      rw [he]
      exact MeasurableSet.empty
  have hfind : Measurable fun s => Nat.find (hp s) := measurable_find hp hm
  refine ⟨fun s => ⟨Nat.find (hp s), (Nat.find_spec (hp s)).fst⟩, ?_,
    fun s => (Nat.find_spec (hp s)).snd⟩
  refine measurable_to_countable' fun i => ?_
  have he : (fun s => (⟨Nat.find (hp s), (Nat.find_spec (hp s)).fst⟩ : Fin M)) ⁻¹' {i}
      = (fun s => Nat.find (hp s)) ⁻¹' {(i : ℕ)} := by
    ext s
    simp only [mem_preimage, mem_singleton_iff, Fin.ext_iff]
  rw [he]
  exact hfind (measurableSet_singleton _)

@[blueprint "lem:lipschitz-cover"
  (statement := /-- \emph{Cover of a Lipschitz class from a net.} Let $S$ be a pseudometric
    space with a $\sigma$-algebra that contains the open sets, and let $z_1,\dots,z_M\in S$
    be a $\rho$-net of $S$. Let $b>0$, $L\ge 0$ and let $\mathcal F$ be the set of functions
    $f:S\to[0,b]$ with $|f(s)-f(s')|\le L\,d(s,s')$. For every integer $k\ge 1$ there is a
    family $(g_v)_{v\in\{0,\dots,k\}^M}$ of $(k+1)^M$ measurable functions $g_v:S\to[0,b]$
    such that every $f\in\mathcal F$ has some $v$ with
    \[
      \sup_{s\in S}|f(s)-g_v(s)|\le L\rho+\frac bk .
    \]
    Explicitly $g_v(s):=\frac bk\,v_{\iota(s)}$, where $\iota$ is the measurable
    nearest-center map of the net, and $v_i:=\lfloor f(z_i)k/b\rfloor$ for a given $f$. -/)]
theorem exists_lipschitz_cover [MeasurableSpace S] [OpensMeasurableSpace S] {M : ℕ}
    {z : Fin M → S} {ρ : ℝ} (hz : ∀ s, ∃ i, dist s (z i) ≤ ρ) {b : ℝ} (hb : 0 < b) {L : ℝ}
    (hL : 0 ≤ L) {k : ℕ} (hk : 0 < k) :
    ∃ g : (Fin M → Fin (k + 1)) → S → ℝ,
      (∀ v, Measurable (g v)) ∧ (∀ v s, g v s ∈ Icc (0 : ℝ) b) ∧
      ∀ f : S → ℝ, (∀ s, f s ∈ Icc (0 : ℝ) b) → (∀ s s', |f s - f s'| ≤ L * dist s s') →
        ∃ v, ∀ s, |f s - g v s| ≤ L * ρ + b / k := by
  obtain ⟨ι, hιm, hι⟩ := exists_measurable_net_index hz
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hδ : 0 < b / k := div_pos hb hkpos
  refine ⟨fun v s => b / k * ((v (ι s) : ℕ) : ℝ), fun v => ?_, fun v s => ?_,
    fun f hf hfL => ?_⟩
  · /-- Step 1 (measurability). $g_v$ is the composition of the measurable map $\iota$ with
    a function on the finite set of indices. -/
    exact (measurable_of_finite fun i : Fin M => b / k * ((v i : ℕ) : ℝ)).comp hιm
  · /-- Step 2 (range). As $0\le v_i\le k$, $0\le\frac bk v_{\iota(s)}\le b$. -/
    have hle : ((v (ι s) : ℕ) : ℝ) ≤ k := by
      exact_mod_cast Nat.lt_succ_iff.1 (v (ι s)).isLt
    constructor
    · exact mul_nonneg hδ.le (Nat.cast_nonneg _)
    · calc b / k * ((v (ι s) : ℕ) : ℝ) ≤ b / k * k := mul_le_mul_of_nonneg_left hle hδ.le
        _ = b := div_mul_cancel₀ b hkpos.ne'
  · /-- Step 3 (the grid). For $y\ge 0$ and $j:=\lfloor y/(b/k)\rfloor$ we have
    $\frac bk j\le y<\frac bk(j+1)$, so $|y-\frac bk j|\le\frac bk$. For $y=f(z_i)\in[0,b]$
    moreover $j\le k$; put $v_i:=\lfloor f(z_i)/(b/k)\rfloor$. -/
    have hgrid : ∀ y : ℝ, 0 ≤ y → |y - b / k * (⌊y / (b / k)⌋₊ : ℝ)| ≤ b / k := by
      intro y hy
      have h2 : (⌊y / (b / k)⌋₊ : ℝ) ≤ y / (b / k) := Nat.floor_le (div_nonneg hy hδ.le)
      have h3 : y / (b / k) < ⌊y / (b / k)⌋₊ + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hδ] at h2
      rw [div_lt_iff₀ hδ] at h3
      rw [abs_le]
      constructor <;> linarith
    have hxk : ∀ i, f (z i) / (b / k) ≤ k := fun i => by
      rw [div_le_iff₀ hδ]
      calc f (z i) ≤ b := (hf (z i)).2
        _ = k * (b / k) := by field_simp
    refine ⟨fun i => ⟨⌊f (z i) / (b / k)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (hxk i))⟩,
      fun s => ?_⟩
    /-- Step 4 (approximation). For $s\in S$ and $i=\iota(s)$,
    $|f(s)-g_v(s)|\le|f(s)-f(z_i)|+|f(z_i)-\frac bk v_i|\le L\,d(s,z_i)+\frac bk
    \le L\rho+\frac bk$. -/
    have h1 : |f s - f (z (ι s))| ≤ L * ρ :=
      (hfL s (z (ι s))).trans (mul_le_mul_of_nonneg_left (hι s) hL)
    exact (abs_sub_le (f s) (f (z (ι s))) _).trans
      (add_le_add h1 (hgrid (f (z (ι s))) (hf (z (ι s))).1))

@[blueprint "cor:lipschitz-cover-metric"
  (statement := /-- \emph{Sup-norm covering number of a Lipschitz class.} Let $S$ be a
    pseudometric space with a $\rho$-net of $M$ points, $b>0$, $L\ge 0$ and $k\ge 1$. Then
    the class of functions $f:S\to[0,b]$ with $|f(s)-f(s')|\le L\,d(s,s')$ is covered, up to
    $L\rho+b/k$ in the sup norm, by a family of $(k+1)^M$ functions with values in $[0,b]$
    (no measurable structure on $S$ is needed for this statement). -/)]
theorem exists_lipschitz_cover_of_net {M : ℕ} {z : Fin M → S} {ρ : ℝ}
    (hz : ∀ s, ∃ i, dist s (z i) ≤ ρ) {b : ℝ} (hb : 0 < b) {L : ℝ} (hL : 0 ≤ L) {k : ℕ}
    (hk : 0 < k) :
    ∃ g : (Fin M → Fin (k + 1)) → S → ℝ,
      Fintype.card (Fin M → Fin (k + 1)) = (k + 1) ^ M ∧ (∀ v s, g v s ∈ Icc (0 : ℝ) b) ∧
      ∀ f : S → ℝ, (∀ s, f s ∈ Icc (0 : ℝ) b) → (∀ s s', |f s - f s'| ≤ L * dist s s') →
        ∃ v, ∀ s, |f s - g v s| ≤ L * ρ + b / k := by
  /-- Equip $S$ with its Borel $\sigma$-algebra and forget the measurability of the cover
  of the lemma; the index set $\{0,\dots,k\}^M$ has $(k+1)^M$ elements. -/
  borelize S
  obtain ⟨g, -, hg, hcov⟩ := exists_lipschitz_cover hz hb hL hk
  exact ⟨g, by rw [Fintype.card_pi_const, Fintype.card_fin], hg, hcov⟩

end Lipschitz

/-! ## The geometric learning rate -/

section Geometric

variable {Ω : Type*} [MeasurableSpace Ω] {H : Type*} {S : Type*} [PseudoMetricSpace S]
  [MeasurableSpace S] [OpensMeasurableSpace S]

@[blueprint "thm:flat-geom-cover"
  (statement := /-- \emph{Geometric learning rate of ERM} (explicit single-scale version of
    the Setting 1 geometric rate). Let $(\Omega,P)$ be a probability space, $S$ a
    pseudometric space with its Borel sets (the represented state space) that has a
    $\rho$-net of $M$ points, and $\sigma:\Omega\to S$ a measurable map. Let $b>0$, $L\ge 0$,
    and let the losses be $\ell_h(x)=f_h(\sigma(x))$ ($h\in\mathcal H$, an arbitrary set),
    where every $f_h:S\to[0,b]$ satisfies $|f_h(s)-f_h(s')|\le L\,d(s,s')$. Let
    $Z_1,\dots,Z_N$ be i.i.d.\ from $P$, $N\ge 1$, $R(h):=\mathbb E\,\ell_h(Z)$ and
    $\widehat R_N(h):=\frac1N\sum_{n=1}^N\ell_h(Z_n)$. Then for every integer $k\ge 1$ and
    every $\alpha>0$, with (inner) probability at least $1-\alpha$ over the sample, for every
    $\xi$ and every $\xi$-approximate minimizer $\hat h$ of $\widehat R_N$,
    \[
      R(\hat h)\le\inf_{h\in\mathcal H}R(h)
        +2\Bigl(b\sqrt{\frac{\log\bigl(2(k+1)^M/\alpha\bigr)}{2N}}
        +2\Bigl(L\rho+\frac bk\Bigr)\Bigr)+\xi ,
    \]
    where $\log\bigl(2(k+1)^M/\alpha\bigr)=M\log(k+1)+\log(2/\alpha)$.

    \emph{The rate (not formalized).} If the state space has doubling dimension $d$ and
    diameter $D$, it has a $\rho$-net of $M\le(2D/\rho)^d$ points for $0<\rho\le D$. Choosing
    $\rho\asymp N^{-1/(d+2)}$ and $k\asymp N^{1/(d+2)}$ gives $M\asymp N^{d/(d+2)}$ and the
    excess risk $O\bigl(N^{-1/(d+2)}\sqrt{\log N}+\sqrt{\log(1/\alpha)/N}\bigr)+\xi$. This
    single-scale bound replaces the rate $\Psi_d(N)$ of the paper; chaining (Dudley's
    entropy integral) would improve the exponent to the paper's $N^{-1/d}$ for $d>2$ and is
    not formalized. -/)]
theorem erm_excess_risk_le_lipschitz (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ}
    (hN : 0 < N) {b : ℝ} (hb : 0 < b) {M : ℕ} {z : Fin M → S} {ρ : ℝ}
    (hz : ∀ s, ∃ i, dist s (z i) ≤ ρ) {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 0 < k) {σ : Ω → S}
    (hσ : AEMeasurable σ P) {f : H → S → ℝ} (hf : ∀ h s, f h s ∈ Icc (0 : ℝ) b)
    (hfL : ∀ h s s', |f h s - f h s'| ≤ L * dist s s') {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin N => P).real
        {ω | ∃ (ξ : ℝ) (hhat : H),
          (∀ h, (∑ n, f hhat (σ (ω n))) / (N : ℝ) ≤ (∑ n, f h (σ (ω n))) / (N : ℝ) + ξ) ∧
          ∃ h, ∫ x, f h (σ x) ∂P
              + 2 * (b * Real.sqrt (Real.log (2 * ((k : ℝ) + 1) ^ M / α) / (2 * N))
                + 2 * (L * ρ + b / k))
              + ξ
            < ∫ x, f hhat (σ x) ∂P}
      ≤ α := by
  /-- Step 1 (cover). By the lemma on the cover of a Lipschitz class there are $(k+1)^M$
  measurable functions $g_v:S\to[0,b]$ such that every $f_h$ is within $L\rho+b/k$ of some
  $g_v$ in the sup norm. Then the functions $c_v:=g_v\circ\sigma$ are measurable with values
  in $[0,b]$ and cover the losses $\ell_h=f_h\circ\sigma$ up to
  $\varepsilon:=L\rho+b/k$. -/
  obtain ⟨g, hgm, hg, hcov⟩ := exists_lipschitz_cover hz hb hL hk
  /-- Step 2 (measurability of the losses). Every $f_h$ is Lipschitz, hence continuous,
  hence Borel measurable, so $\ell_h=f_h\circ\sigma$ is measurable. -/
  have hfm : ∀ h, Measurable (f h) := fun h => by
    have hlip : LipschitzWith L.toNNReal (f h) := LipschitzWith.of_dist_le_mul fun s s' => by
      rw [Real.dist_eq, Real.coe_toNNReal L hL]
      exact hfL h s s'
    exact hlip.continuous.measurable
  /-- Step 3. Apply the learning rate of ERM over a class with a finite cover, with
  $K=(k+1)^M$ centers. -/
  have hcard : (Fintype.card (Fin M → Fin (k + 1)) : ℝ) = ((k : ℝ) + 1) ^ M := by
    rw [Fintype.card_pi_const, Fintype.card_fin]
    push_cast
    ring
  have key := erm_excess_risk_le_cover P hN hb (ℓ := fun h x => f h (σ x))
    (c := fun v x => g v (σ x)) (fun h => (hfm h).comp_aemeasurable hσ)
    (fun v => (hgm v).comp_aemeasurable hσ) (fun v => ae_of_all _ fun x => hg v (σ x))
    (fun h => (hcov (f h) (hf h) (hfL h)).imp fun v hv x => hv (σ x)) hα
  rw [hcard] at key
  exact key

end Geometric

end LeanStatProve.Hier
