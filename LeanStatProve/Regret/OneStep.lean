import LeanStatProve.Setting.Learning

/-!
# One-step greedy regret (`lem:app-onestep`)

Stated for an arbitrary target score `Q`; the paper's case is `Q = Q_t^*`.
-/

open Set
open scoped ENNReal

namespace LeanStatProve

variable {X A : Type*}

@[blueprint "lem:app-onestep"
  (statement := /-- \emph{One-step greedy regret.} Fix a state $x$, a candidate set
    $\mathcal C$, a target score $Q$ and a learned score $\widehat Q$. If
    $\sup_{a:(x,a)\in\mathcal C}|\widehat Q(x,a)-Q(x,a)|\le\varepsilon$ and $\hat a$ is greedy
    for $\widehat Q$ at $x$, then
    \[
      Q(x,a)-Q(x,\hat a)\le 2\varepsilon\qquad\text{for every } a \text{ with } (x,a)\in\mathcal C,
    \]
    i.e.\ $\sup_{a:(x,a)\in\mathcal C}Q(x,a)-Q(x,\hat a)\le 2\varepsilon$. -/)]
theorem IsGreedyAt.regret_le {C : Set (X × A)} {Qhat Q : X × A → ℝ} {x : X} {ahat : A}
    {ε : ℝ} (hg : IsGreedyAt C Qhat x ahat)
    (herr : ∀ a, (x, a) ∈ C → |Qhat (x, a) - Q (x, a)| ≤ ε) :
    (∀ a, (x, a) ∈ C → Q (x, a) - Q (x, ahat) ≤ 2 * ε) ∧
      (⨆ a : slice C x, Q (x, (a : A))) - Q (x, ahat) ≤ 2 * ε := by
  /-- For a candidate action $a$:
  $Q(x,a)\le\widehat Q(x,a)+\varepsilon\le\widehat Q(x,\hat a)+\varepsilon
  \le Q(x,\hat a)+2\varepsilon$, by the error bound at $a$, greediness, and the error bound
  at $\hat a$. -/
  have h1 : ∀ a, (x, a) ∈ C → Q (x, a) - Q (x, ahat) ≤ 2 * ε := by
    intro a ha
    have h₁ := abs_le.mp (herr a ha)
    have h₂ := abs_le.mp (herr ahat hg.1)
    have h₃ := hg.2 a ha
    linarith [h₁.1, h₂.2]
  refine ⟨h1, ?_⟩
  /-- The slice is nonempty (it contains $\hat a$), so the bound passes to the supremum. -/
  have : Nonempty (slice C x) := ⟨⟨ahat, hg.1⟩⟩
  have h2 : (⨆ a : slice C x, Q (x, (a : A))) ≤ Q (x, ahat) + 2 * ε :=
    ciSup_le fun a => by
      have := h1 a a.2
      linarith
  linarith

@[blueprint "lem:gap-onestep"
  (statement := /-- \emph{No regret above the gap.} In the situation of the one-step lemma,
    assume moreover that $Q(x,\cdot)$ is bounded above on the slice. If the action gap of $Q$
    at $x$ exceeds $2\varepsilon$, the greedy action is optimal among the candidates:
    $Q(x,a)\le Q(x,\hat a)$ for every $a$ with $(x,a)\in\mathcal C$. -/)]
theorem IsGreedyAt.optimal_of_lt_gap {C : Set (X × A)} {Qhat Q : X × A → ℝ} {x : X} {ahat : A}
    {ε : ℝ} (hg : IsGreedyAt C Qhat x ahat)
    (herr : ∀ a, (x, a) ∈ C → |Qhat (x, a) - Q (x, a)| ≤ ε)
    (hbdd : BddAbove (range fun a : slice C x => Q (x, (a : A))))
    (hgap : ENNReal.ofReal (2 * ε) < actionGap Q C x) :
    ∀ a, (x, a) ∈ C → Q (x, a) ≤ Q (x, ahat) := by
  intro a ha
  /-- Let $V:=\sup_{a:(x,a)\in\mathcal C}Q(x,a)$. By the one-step lemma,
  $V-Q(x,\hat a)\le 2\varepsilon$. -/
  have hreg := (hg.regret_le herr).2
  have hale : Q (x, a) ≤ ⨆ a : slice C x, Q (x, (a : A)) := le_ciSup hbdd ⟨a, ha⟩
  /-- If $Q(x,a)>Q(x,\hat a)$ for some candidate $a$, then $Q(x,\hat a)<V$, i.e.\ $\hat a$ is
  a strictly suboptimal candidate, and the gap is at most $V-Q(x,\hat a)\le 2\varepsilon$:
  a contradiction. -/
  by_contra hlt
  have hlt' : Q (x, ahat) < ⨆ a : slice C x, Q (x, (a : A)) :=
    lt_of_lt_of_le (not_le.mp hlt) hale
  have hgap' : actionGap Q C x ≤ ENNReal.ofReal (2 * ε) := by
    unfold actionGap
    exact iInf_le_of_le ahat (iInf_le_of_le hg.1 (iInf_le_of_le hlt'
      (ENNReal.ofReal_le_ofReal hreg)))
  exact absurd hgap (not_lt.mpr hgap')

end LeanStatProve
