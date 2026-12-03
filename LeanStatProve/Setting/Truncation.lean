import LeanStatProve.Setting.VerifierSystem

/-!
# Truncation of overflow states (definitions)

Definitions of Appendix B of the paper (*Variable Number of Goals and Truncation*).
The set `O` of *overflow states* stands for the proof states whose total goal mass exceeds
the cap `W`. The truncated system makes every overflow state an absorbing failure state.

This module contains definitions only.
-/

open Set

namespace LeanStatProve.VerifierSystem

variable {X A : Type*}

open Classical in
@[blueprint "def:truncate"
  (statement := /-- The \emph{truncated system} for a set $\mathsf O\subseteq\mathcal X$ of
    overflow states: every overflow state is made an absorbing failure state, i.e.
    $F_{\le W}(x,a)=x$ for $x\in\mathsf O$, $F_{\le W}(x,a)=F(x,a)$ otherwise, and
    $\mathsf G_{\le W}=\mathsf G\setminus\mathsf O$. -/)]
noncomputable def truncate (S : VerifierSystem X A) (O : Set X) : VerifierSystem X A where
  step x a := if x ∈ O then x else S.step x a
  solved := S.solved \ O

@[blueprint "def:overflow"
  (statement := /-- The \emph{overflow event} of a policy $\pi$ run with budget $B$:
    $\mathsf{Overflow}:=\{\exists s\le B:\ X_s\in\mathsf O\}$, as a set of initial states. -/)]
def overflowSet (S : VerifierSystem X A) (π : ℕ → X → A) (B : ℕ) (O : Set X) : Set X :=
  {x | ∃ s ≤ B, S.traj π B s x ∈ O}

end LeanStatProve.VerifierSystem
