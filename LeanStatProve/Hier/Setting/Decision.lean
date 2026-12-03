import Mathlib
import Architect

/-!
# Decisions, top-`k` lists and imitation error (definitions)

Definitions for the analysis of imitation-learned provers with a top-`k` search wrapper
(*Common Assumptions* and the standing conventions of the proofs appendix).

* Pointwise quantities for a teacher distribution `Q` and a student distribution `P` on a
  finite action set: top-`k` lists (`IsTopK`), mass outside a list (`massOutside`), the
  gap between the list and its complement (`IsGapLB`, `topGap`), the Kullback-Leibler
  divergence, cross entropy and entropy (`klFin`, `ceFin`, `entFin`).
* Quantities of one decision type, integrated over a distribution `μ` of decision states:
  the omission probability, the intrinsic top-`k` loss `η`, the imitation error `e(π)`, the
  log-loss risk, and the margin condition.
* Teacher certificates as random finite sequences of decisions (`DecisionProcess`), their
  occurrence measure and average length.

This module contains definitions only.

## Conventions

* The action type `A` of a decision type is finite. State-dependent candidate sets are
  modelled by distributions that vanish outside the candidates.
* Distributions on `A` are functions `A → ℝ` satisfying `IsPMF`.
* Top-`k` lists are described by the property `IsTopK`, so every statement holds for every
  tie-breaking rule.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LeanStatProve.Hier

section Pointwise

variable {A : Type*} [Fintype A] [DecidableEq A]

@[blueprint "def:pmf"
  (statement := /-- A function $p:\mathcal A\to\mathbb R$ on a finite set is a
    \emph{probability vector} if $p(a)\ge 0$ for all $a$ and $\sum_a p(a)=1$. -/)]
structure IsPMF (p : A → ℝ) : Prop where
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ a, 0 ≤ p a
  /-- Probabilities sum to one. -/
  sum_eq_one : ∑ a, p a = 1

@[blueprint "def:topk"
  (statement := /-- A set $T\subseteq\mathcal A$ is a \emph{top-$k$ list} of $p$ if $|T|=k$ and
    $p(b)\le p(a)$ for all $a\in T$, $b\notin T$. Ties may be broken arbitrarily: every
    statement about top-$k$ lists holds for every list with this property. -/)]
def IsTopK (p : A → ℝ) (k : ℕ) (T : Finset A) : Prop :=
  T.card = k ∧ ∀ a ∈ T, ∀ b ∉ T, p b ≤ p a

@[blueprint "def:mass-outside"
  (statement := /-- The mass that $p$ puts outside a list $T$:
    $p(T^c)=\sum_{a\notin T}p(a)$. For the teacher distribution $Q$ and its own top-$k$ list
    this is the \emph{teacher top-$k$ mass loss} $\eta_k(s)$; for the teacher distribution and
    the student's list it is the conditional probability that the teacher action is omitted. -/)]
def massOutside (p : A → ℝ) (T : Finset A) : ℝ :=
  ∑ a ∈ Tᶜ, p a

@[blueprint "def:gap-lb"
  (statement := /-- A number $\Delta$ is a \emph{lower bound of the gap} of $p$ at the list $T$
    if $\Delta\le p(a)-p(b)$ for all $a\in T$, $b\notin T$. -/)]
def IsGapLB (p : A → ℝ) (T : Finset A) (Δ : ℝ) : Prop :=
  ∀ a ∈ T, ∀ b ∉ T, Δ ≤ p a - p b

@[blueprint "def:top-gap"
  (statement := /-- The gap $\Delta_k:=\min_{a\in T,\,b\notin T}(p(a)-p(b))$ between a list
    $T$ and its complement; for a top-$k$ list this is the difference
    $p_{(k)}-p_{(k+1)}$ between the $k$-th and $(k+1)$-th largest probabilities. (Set to $1$
    when $T$ or its complement is empty.) -/)]
noncomputable def topGap (p : A → ℝ) (T : Finset A) : ℝ :=
  if h : (T ×ˢ Tᶜ).Nonempty then (T ×ˢ Tᶜ).inf' h (fun x => p x.1 - p x.2) else 1

@[blueprint "def:kl-fin"
  (statement := /-- The Kullback--Leibler divergence
    $\mathrm{KL}(Q\|P)=\sum_a Q(a)\log\frac{Q(a)}{P(a)}$ of two probability vectors on a finite
    set (used only when $P(a)=0$ implies $Q(a)=0$). -/)]
noncomputable def klFin (Q P : A → ℝ) : ℝ :=
  ∑ a, Q a * Real.log (Q a / P a)

@[blueprint "def:ce-fin"
  (statement := /-- The cross entropy $\mathrm{CE}(Q,P)=-\sum_a Q(a)\log P(a)$: the expected
    log-loss of the student $P$ on an action drawn from the teacher $Q$. -/)]
noncomputable def ceFin (Q P : A → ℝ) : ℝ :=
  -∑ a, Q a * Real.log (P a)

@[blueprint "def:ent-fin"
  (statement := /-- The Shannon entropy $H(Q)=-\sum_a Q(a)\log Q(a)$. -/)]
noncomputable def entFin (Q : A → ℝ) : ℝ :=
  -∑ a, Q a * Real.log (Q a)

end Pointwise

section Integrated

variable {S A : Type*} [MeasurableSpace S] [Fintype A] [DecidableEq A]

@[blueprint "def:omission-prob"
  (statement := /-- For a distribution $\mu$ of decision states, a teacher kernel $q$ and a
    family of lists $K(s)\subseteq\mathcal A$, the \emph{omission probability}
    $\mathbb P_{S\sim\mu,\,A\sim q(\cdot\mid S)}(A\notin K(S))=\int q(K(s)^c\mid s)\,\mu(ds)$.
    With the teacher's own top-$k$ lists $K=T_k(q)$ this is the \emph{intrinsic search loss}
    $\eta=\mathbb E[\eta_k(S)]$; with the student's lists $K=T_k(\pi)$ it is the probability
    that the teacher action is omitted from the student's list. -/)]
noncomputable def omissionProb (μ : Measure S) (q : S → A → ℝ) (K : S → Finset A) : ℝ :=
  ∫ s, massOutside (q s) (K s) ∂μ

@[blueprint "def:imitation-error"
  (statement := /-- The \emph{one-step imitation error}
    $e(\pi):=\mathbb E_{S\sim\mu}\bigl[\mathrm{KL}(q(\cdot\mid S)\,\|\,
      \pi(\cdot\mid S))\bigr]$. -/)]
noncomputable def imitationError (μ : Measure S) (q π : S → A → ℝ) : ℝ :=
  ∫ s, klFin (q s) (π s) ∂μ

@[blueprint "def:logloss-risk"
  (statement := /-- The \emph{log-loss risk}
    $R(\pi):=\mathbb E_{S\sim\mu,\,A\sim q(\cdot\mid S)}[-\log\pi(A\mid S)]
      =\mathbb E_{S\sim\mu}[\mathrm{CE}(q(\cdot\mid S),\pi(\cdot\mid S))]$. -/)]
noncomputable def logLossRisk (μ : Measure S) (q π : S → A → ℝ) : ℝ :=
  ∫ s, ceFin (q s) (π s) ∂μ

@[blueprint "def:teacher-entropy"
  (statement := /-- The conditional entropy of the teacher,
    $\bar H:=\mathbb E_{S\sim\mu}[H(q(\cdot\mid S))]$. -/)]
noncomputable def teacherEntropy (μ : Measure S) (q : S → A → ℝ) : ℝ :=
  ∫ s, entFin (q s) ∂μ

@[blueprint "def:decision-model"
  (statement := /-- A \emph{decision model} $(\mu,q,\pi)$ of one decision type: $\mu$ is a
    distribution of decision states, the teacher $q(\cdot\mid s)$ and the student
    $\pi(\cdot\mid s)$ are probability vectors depending measurably on $s$, the student puts
    positive mass wherever the teacher does, and
    $s\mapsto\mathrm{KL}(q(\cdot\mid s)\|\pi(\cdot\mid s))$ is integrable. -/)]
structure IsDecisionModel (μ : Measure S) (q π : S → A → ℝ) : Prop where
  /-- The teacher is a probability vector at every state. -/
  q_pmf : ∀ s, IsPMF (q s)
  /-- The student is a probability vector at every state. -/
  π_pmf : ∀ s, IsPMF (π s)
  /-- The teacher is absolutely continuous with respect to the student. -/
  ac : ∀ s a, π s a = 0 → q s a = 0
  /-- The teacher depends measurably on the state. -/
  q_meas : ∀ a, Measurable fun s => q s a
  /-- The student depends measurably on the state. -/
  π_meas : ∀ a, Measurable fun s => π s a
  /-- The imitation error is finite. -/
  kl_int : Integrable (fun s => klFin (q s) (π s)) μ

@[blueprint "def:measurable-list"
  (statement := /-- A family of lists $K(s)\subseteq\mathcal A$ is \emph{measurable} if
    $\{s: a\in K(s)\}$ is measurable for every action $a$. -/)]
def MeasurableList (K : S → Finset A) : Prop :=
  ∀ a, MeasurableSet {s | a ∈ K s}

@[blueprint "ass:margin"
  (statement := /-- \emph{Tsybakov-type margin condition.} Let $\Delta_k(s)$ be (a measurable
    lower bound of) the gap between the $k$-th and $(k+1)$-th teacher probabilities, i.e.\
    $\Delta_k(s)\le q(a\mid s)-q(b\mid s)$ for $a\in T_k(q(\cdot\mid s))$,
    $b\notin T_k(q(\cdot\mid s))$. There are constants $C,\beta>0$ with
    \[
      \mathbb P_{S\sim\mu}(\Delta_k(S)\le u)\le C u^{\beta}\qquad(u>0).
    \] -/)]
structure MarginCond (μ : Measure S) (q : S → A → ℝ) (TQ : S → Finset A) (Δ : S → ℝ)
    (C β : ℝ) : Prop where
  /-- `Δ s` is a lower bound of the teacher's gap at its list. -/
  gap : ∀ s, IsGapLB (q s) (TQ s) (Δ s)
  /-- The gap function is measurable. -/
  meas : Measurable Δ
  /-- The constant is positive. -/
  C_pos : 0 < C
  /-- The exponent is positive. -/
  β_pos : 0 < β
  /-- The margin tail bound. -/
  tail : ∀ u : ℝ, 0 < u → μ.real {s | Δ s ≤ u} ≤ C * u ^ β

@[blueprint "def:c-margin"
  (statement := /-- The constant of the top-$k$ omission bound of the paper,
    \[
      c(C,\beta)=C^{2/(\beta+2)}\Bigl[\bigl(\tfrac4\beta\bigr)^{\beta/(\beta+2)}
        +2\bigl(\tfrac\beta4\bigr)^{2/(\beta+2)}\Bigr].
    \] -/)]
noncomputable def cMargin (C β : ℝ) : ℝ :=
  C ^ (2 / (β + 2)) * ((4 / β) ^ (β / (β + 2)) + 2 * (β / 4) ^ (2 / (β + 2)))

@[blueprint "def:c-margin-sharp"
  (statement := /-- The constant of the improved top-$k$ omission bound,
    \[
      c'(C,\beta)=2^{(\beta+1)/(\beta+2)}\,C^{1/(\beta+2)}
        \Bigl[\bigl(\tfrac2\beta\bigr)^{\beta/(\beta+2)}
        +\bigl(\tfrac\beta2\bigr)^{2/(\beta+2)}\Bigr].
    \] -/)]
noncomputable def cMarginSharp (C β : ℝ) : ℝ :=
  2 ^ ((β + 1) / (β + 2)) * C ^ (1 / (β + 2))
    * ((2 / β) ^ (β / (β + 2)) + (β / 2) ^ (2 / (β + 2)))

end Integrated

section Trace

variable {Ω S A : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A]

@[blueprint "def:decision-process"
  (statement := /-- A \emph{decision process} (a teacher certificate as a random object) on a
    sample space $\Omega$: a random length $L(\omega)\in\mathbb N$ and decisions
    $(S_i(\omega),A_i(\omega))\in\mathcal S\times\mathcal A$, of which only those with
    $i<L(\omega)$ matter. This represents the trace
    $Y=((S_1,A_1),\dots,(S_L,A_L))$ of a successful teacher proof. -/)]
structure DecisionProcess (Ω S A : Type*) where
  /-- The number of decisions of the certificate. -/
  len : Ω → ℕ
  /-- The `i`-th decision (state and teacher action); relevant for `i < len ω`. -/
  dec : ℕ → Ω → S × A

namespace DecisionProcess

@[blueprint "def:decision-process-measurable"
  (statement := /-- A decision process is \emph{measurable} if its length and all its
    decisions are measurable. -/)]
structure IsMeasurable (Y : DecisionProcess Ω S A) : Prop where
  /-- The length is measurable. -/
  len : Measurable Y.len
  /-- Every decision is measurable. -/
  dec : ∀ i, Measurable (Y.dec i)

@[blueprint "def:occ"
  (statement := /-- The (unnormalized) \emph{occurrence measure} of a decision process:
    $\nu(E):=\mathbb E\bigl[\#\{i<L:(S_i,A_i)\in E\}\bigr]$. Its total mass is the average
    length $\mathbb E[L]$, and $\nu/\mathbb E[L]$ is the occurrence-weighted decision law
    $\mathcal D$ of the paper:
    $\mathbb E\bigl[\sum_{i=1}^{L}f(S_i,A_i)\bigr]=\mathbb E[L]\cdot\mathbb E_{\mathcal D}[f]$. -/)]
noncomputable def occ (Y : DecisionProcess Ω S A) (P : Measure Ω) : Measure (S × A) :=
  Measure.sum fun i : ℕ => (P.restrict {ω | i < Y.len ω}).map (Y.dec i)

@[blueprint "def:mean-len"
  (statement := /-- The average number of decisions $L:=\mathbb E[L(\omega)]$. -/)]
noncomputable def meanLen (Y : DecisionProcess Ω S A) (P : Measure Ω) : ℝ :=
  ∫ ω, (Y.len ω : ℝ) ∂P

@[blueprint "def:omitted"
  (statement := /-- The event that some teacher decision is \emph{omitted} from the lists
    $K(s)$: there is $i<L$ with $A_i\notin K(S_i)$. -/)]
def omitted (Y : DecisionProcess Ω S A) (K : S → Set A) : Set Ω :=
  {ω | ∃ i < Y.len ω, (Y.dec i ω).2 ∉ K (Y.dec i ω).1}

@[blueprint "def:has-law"
  (statement := /-- The pair $(\mu,q)$ is the \emph{occurrence law} of a decision process if
    its occurrence measure is $\mathbb E[L]\cdot(\mu\otimes q)$, i.e.\
    $\nu(E\times\{a\})=\mathbb E[L]\int_E q(a\mid s)\,\mu(ds)$ for all measurable $E$ and all
    actions $a$. Then $\mu$ is the state marginal of $\mathcal D$ and $q$ is the
    success-conditioned one-step teacher kernel. -/)]
def HasLaw [Fintype A] (Y : DecisionProcess Ω S A) (P : Measure Ω) (μ : Measure S)
    (q : S → A → ℝ) : Prop :=
  ∀ (a : A) (E : Set S), MeasurableSet E →
    Y.occ P (E ×ˢ {a}) = ENNReal.ofReal (Y.meanLen P) * ∫⁻ s in E, ENNReal.ofReal (q s a) ∂μ

end DecisionProcess

end Trace

section Setting

variable {Ω : Type*} [MeasurableSpace Ω]

@[blueprint "def:imitation-setting"
  (statement := /-- An \emph{imitation setting} of one decision type, on a probability space
    $(\Omega,\mathbb P)$ of test theorems together with a successful teacher certificate:
    a measurable decision process $Y$ of integrable length, its occurrence law $(\mu,q)$
    (state distribution and success-conditioned teacher kernel), a student $\pi$ such that
    $(\mu,q,\pi)$ is a decision model, a list size $k$, and measurable top-$k$ lists
    $T_k(q(\cdot\mid s))$ and $T_k(\pi(\cdot\mid s))$. The quantities of the paper are
    $L=\mathbb E[\mathrm{len}]$, $\eta=\mathbb P(A\notin T_k(q(\cdot\mid S)))$ and
    $e(\pi)=\mathbb E[\mathrm{KL}(q\|\pi)]$. -/)]
structure ImitationSetting (P : Measure Ω) (S A : Type*) [MeasurableSpace S]
    [MeasurableSpace A] [Fintype A] [DecidableEq A] where
  /-- The teacher certificate. -/
  Y : DecisionProcess Ω S A
  /-- The distribution of decision states (state marginal of the occurrence law). -/
  μ : Measure S
  /-- The success-conditioned teacher kernel. -/
  q : S → A → ℝ
  /-- The student kernel. -/
  π : S → A → ℝ
  /-- The list size. -/
  k : ℕ
  /-- The teacher's top-`k` lists. -/
  TQ : S → Finset A
  /-- The student's top-`k` lists. -/
  TP : S → Finset A
  /-- The certificate is measurable. -/
  Y_meas : Y.IsMeasurable
  /-- The certificate length is integrable. -/
  len_int : Integrable (fun ω => (Y.len ω : ℝ)) P
  /-- The state distribution is a probability measure. -/
  μ_prob : IsProbabilityMeasure μ
  /-- Teacher and student form a decision model. -/
  model : IsDecisionModel μ q π
  /-- `(μ, q)` is the occurrence law of the certificate. -/
  law : Y.HasLaw P μ q
  /-- `TQ s` is a top-`k` list of the teacher. -/
  TQ_topk : ∀ s, IsTopK (q s) k (TQ s)
  /-- `TP s` is a top-`k` list of the student. -/
  TP_topk : ∀ s, IsTopK (π s) k (TP s)
  /-- The teacher's lists are measurable. -/
  TQ_meas : MeasurableList TQ
  /-- The student's lists are measurable. -/
  TP_meas : MeasurableList TP

namespace ImitationSetting

variable {P : Measure Ω} {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A]
  [DecidableEq A]

@[blueprint "def:setting-L"
  (statement := /-- The average number of decisions $L=\mathbb E[\mathrm{len}]$ of an
    imitation setting. -/)]
noncomputable def L (D : ImitationSetting P S A) : ℝ := D.Y.meanLen P

@[blueprint "def:setting-eta"
  (statement := /-- The intrinsic search loss
    $\eta=\mathbb E_{S\sim\mathcal D}[\eta_k(S)]$ of an imitation setting. -/)]
noncomputable def η (D : ImitationSetting P S A) : ℝ := omissionProb D.μ D.q D.TQ

@[blueprint "def:setting-e"
  (statement := /-- The one-step imitation error $e(\pi)$ of an imitation setting. -/)]
noncomputable def e (D : ImitationSetting P S A) : ℝ := imitationError D.μ D.q D.π

@[blueprint "def:setting-risk"
  (statement := /-- The log-loss risk $R(\pi)$ of an imitation setting. -/)]
noncomputable def risk (D : ImitationSetting P S A) : ℝ := logLossRisk D.μ D.q D.π

@[blueprint "def:setting-omitted"
  (statement := /-- The event that some teacher decision is omitted from the student's
    top-$k$ list. -/)]
def omitted (D : ImitationSetting P S A) : Set Ω := D.Y.omitted fun s => (D.TP s : Set A)

end ImitationSetting

end Setting

end LeanStatProve.Hier
