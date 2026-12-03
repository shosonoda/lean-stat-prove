import LeanStatProve.Setting.VerifierSystem

/-!
# Offline action-value learning (definitions)

Definitions of Section 3 of the paper (*Offline Action-Value Learning*):

* greedy actions, candidate retention, relevant states, the action gap, the conditional
  occupancy law and the margin condition (used by the regret analysis);
* the regression model at one remaining horizon: concentration set, hypothesis class,
  exploration distribution, rollout-label kernel, the sample space and its law, (approximate)
  minimax regression, and the error terms `epsApp`, `covRadius`, `noiseRadius`, `eps`.

This module contains definitions only.

## Conventions

* State-action pairs are elements of `X × A`; functions of pairs are `X × A → ℝ`.
* The regression model is stated on an arbitrary pseudo-metric space `Z` with a target function
  `Q : Z → ℝ`; the paper's setting is `Z = X × A`, `Q = Q_t^*`.
* All conditions are imposed *on the concentration set* `C ⊆ Z` only.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace LeanStatProve

/-! ## Greedy actions, retention, relevant states -/

section Greedy

variable {X A : Type*}

@[blueprint "def:slice"
  (statement := /-- The slice of a set $\mathcal C\subseteq\mathcal X\times\mathcal A$ at a
    state $x$: $\mathcal A(x):=\{a:(x,a)\in\mathcal C\}$. -/)]
def slice (C : Set (X × A)) (x : X) : Set A :=
  {a | (x, a) ∈ C}

@[blueprint "def:greedy"
  (statement := /-- An action $a$ is \emph{greedy} for a score $\widehat Q$ at $x$ over the
    candidate set $\mathcal C$ if $(x,a)\in\mathcal C$ and
    $\widehat Q(x,a')\le\widehat Q(x,a)$ for every $a'$ with $(x,a')\in\mathcal C$, i.e.
    $a\in\operatorname{argmax}_{a':(x,a')\in\mathcal C}\widehat Q(x,a')$. -/)]
def IsGreedyAt (C : Set (X × A)) (Qhat : X × A → ℝ) (x : X) (a : A) : Prop :=
  (x, a) ∈ C ∧ ∀ a', (x, a') ∈ C → Qhat (x, a') ≤ Qhat (x, a)

namespace VerifierSystem

variable (S : VerifierSystem X A)

@[blueprint "def:retains"
  (statement := /-- \emph{Candidate retention} at $x$ and remaining horizon $t$: there is an
    optimal Bellman action inside the candidate set, i.e. $a^*$ with $(x,a^*)\in\mathcal C$ and
    $Q_t^*(x,a^*)=\sup_{a\in\mathcal A}Q_t^*(x,a)$. -/)]
def Retains (C : Set (X × A)) (t : ℕ) (x : X) : Prop :=
  ∃ a, (x, a) ∈ C ∧ ∀ a', S.Qstar t (x, a') ≤ S.Qstar t (x, a)

@[blueprint "def:along"
  (statement := /-- A property $P_t(x)$ holds \emph{on the relevant states} of a policy $\pi$
    run with budget $B$ from $X_0\sim q_0$ if, for $q_0$-almost every initial state, it holds
    at every state $X_{s-1}$ visited before solution ($T_{\mathsf G}\ge s$, $1\le s\le B$) with
    the corresponding remaining horizon $t=B-s+1$. -/)]
def Along [MeasurableSpace X] (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X)
    (P : ℕ → X → Prop) : Prop :=
  ∀ᵐ x₀ ∂q₀, ∀ s : ℕ, 1 ≤ s → s ≤ B → (s : ℕ∞) ≤ S.hit π B x₀ →
    P (B - s + 1) (S.traj π B (s - 1) x₀)

end VerifierSystem

@[blueprint "def:gap"
  (statement := /-- The \emph{action gap} of a score $Q$ at $x$ over the candidate set
    $\mathcal C$: the difference between the best candidate value
    $\sup_{a:(x,a)\in\mathcal C}Q(x,a)$ and the supremum of the strictly smaller candidate
    values (the ``second-best'' value). It is $+\infty$ when no candidate action is strictly
    suboptimal. -/)]
noncomputable def actionGap (Q : X × A → ℝ) (C : Set (X × A)) (x : X) : ℝ≥0∞ :=
  ⨅ (b : A) (_ : (x, b) ∈ C) (_ : Q (x, b) < ⨆ a : slice C x, Q (x, (a : A))),
    ENNReal.ofReal ((⨆ a : slice C x, Q (x, (a : A))) - Q (x, b))

namespace VerifierSystem

variable (S : VerifierSystem X A) [MeasurableSpace X]

@[blueprint "def:occupancy"
  (statement := /-- The conditional occupancy law given non-solution,
    $O_s^{\pi}:=\mathcal L(X_{s-1}\mid T_{\mathsf G}\ge s)$. -/)]
noncomputable def occupancy (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X) (s : ℕ) : Measure X :=
  (ProbabilityTheory.cond q₀ {x | (s : ℕ∞) ≤ S.hit π B x}).map (S.traj π B (s - 1))

@[blueprint "def:margin"
  (statement := /-- The \emph{margin condition} with constants $C_\Delta>0$, $\beta\ge 0$:
    for every $s=1,\dots,B$ and every $u\ge 0$,
    $O_s^{\pi}(\Delta_t\le u)\le C_\Delta u^\beta$ with $t=B-s+1$, where $\Delta_t$ is the
    action gap of $Q_t^*$ over the candidate set $\mathcal C_t$. -/)]
def MarginCondition (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X) (C : ℕ → Set (X × A))
    (CΔ β : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ B → ∀ u : ℝ, 0 ≤ u →
    S.occupancy π B q₀ s
        {x | actionGap (S.Qstar (B - s + 1)) (C (B - s + 1)) x ≤ ENNReal.ofReal u}
      ≤ ENNReal.ofReal (CΔ * u ^ β)

@[blueprint "eq:main-occ"
  (statement := /-- The \emph{occupancy-sensitive provability bound} for error levels
    $(\varepsilon_t)_t$:
    \[
      \mathrm{SP}_B^{\pi}(q_0)\ \ge\ \mathrm{SP}_B^*(q_0)
      -2\sum_{s=1}^B\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)\,\varepsilon_{B-s+1}.
    \] -/)]
def OccupancyBound (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X) (ε : ℕ → ℝ) : Prop :=
  S.SPstar B q₀ - 2 * ∑ s ∈ Finset.Icc 1 B, S.unsolvedMass π B q₀ s * ε (B - s + 1)
    ≤ S.SP π B q₀

@[blueprint "eq:main-margin"
  (statement := /-- The \emph{fast-rate provability bound} for error levels
    $(\varepsilon_t)_t$ and margin constants $C_\Delta,\beta$:
    \[
      \mathrm{SP}_B^{\pi}(q_0)\ \ge\ \mathrm{SP}_B^*(q_0)
      -C_\Delta\sum_{s=1}^B\mathbb P_{q_0}^{\pi}(T_{\mathsf G}\ge s)\,
      (2\varepsilon_{B-s+1})^{\beta+1}.
    \]
    The paper states it with the constant $2C_\Delta$, which is weaker. -/)]
def MarginBound (π : ℕ → X → A) (B : ℕ) (q₀ : Measure X) (ε : ℕ → ℝ) (CΔ β : ℝ) : Prop :=
  S.SPstar B q₀
      - CΔ * ∑ s ∈ Finset.Icc 1 B, S.unsolvedMass π B q₀ s * (2 * ε (B - s + 1)) ^ (β + 1)
    ≤ S.SP π B q₀

end VerifierSystem

end Greedy

/-! ## The regression model at one remaining horizon -/

section Regression

variable {Z : Type*}

@[blueprint "def:sample"
  (statement := /-- The sample at one remaining horizon: $N$ query points $Z_i$, each with $m$
    real-valued rollout labels $Y_{i,1},\dots,Y_{i,m}$. -/)]
abbrev Sample (Z : Type*) (N m : ℕ) : Type _ :=
  Fin N → Z × (Fin m → ℝ)

@[blueprint "def:label-mean"
  (statement := /-- The averaged rollout label $\bar Y_i:=m^{-1}\sum_{j=1}^m Y_{i,j}$. -/)]
noncomputable def labelMean {m : ℕ} (y : Fin m → ℝ) : ℝ :=
  (∑ j, y j) / m

@[blueprint "def:max-dev"
  (statement := /-- The empirical minimax loss of $h$ on a sample:
    $\max_{1\le i\le N}|h(Z_i)-\bar Y_i|$. -/)]
noncomputable def maxDev {N m : ℕ} (h : Z → ℝ) (ω : Sample Z N m) : ℝ :=
  ⨆ i : Fin N, |h (ω i).1 - labelMean (ω i).2|

@[blueprint "def:minimax"
  (statement := /-- $\hat h$ is a $\xi$-approximate \emph{minimax regression} estimator in the
    class $\mathcal H$ on a sample if $\hat h\in\mathcal H$ and
    $\max_i|\hat h(Z_i)-\bar Y_i|\le\max_i|h(Z_i)-\bar Y_i|+\xi$ for every $h\in\mathcal H$.
    The case $\xi=0$ is the exact minimax regression of the paper. -/)]
def IsApproxMinimax {N m : ℕ} (H : Set (Z → ℝ)) (ξ : ℝ) (hhat : Z → ℝ) (ω : Sample Z N m) :
    Prop :=
  hhat ∈ H ∧ ∀ h ∈ H, maxDev hhat ω ≤ maxDev h ω + ξ

@[blueprint "def:eps-app"
  (statement := /-- The approximation error of the class $\mathcal H$ for the target $Q$ on
    $\mathcal C$:
    $\varepsilon_{\mathrm{app}}:=\inf_{h\in\mathcal H}\|h-Q\|_{L_\infty(\mathcal C)}$. -/)]
noncomputable def epsApp (H : Set (Z → ℝ)) (Q : Z → ℝ) (C : Set Z) : ℝ :=
  ⨅ h : H, ⨆ z : C, |(h : Z → ℝ) z - Q z|

@[blueprint "def:cov-radius"
  (statement := /-- The covering radius reached by $N$ i.i.d.\ queries with confidence
    parameter $\delta$:
    $\eta:=C_{\mathrm{cov}}\,c^{-1/d}\bigl(\log(4N/\delta)/N\bigr)^{1/d}$ with the explicit
    constant $C_{\mathrm{cov}}=4$. -/)]
noncomputable def covRadius (c d : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  4 * c ^ (-1 / d) * (Real.log (4 * N / δ) / N) ^ (1 / d)

@[blueprint "def:noise-radius"
  (statement := /-- The Hoeffding radius of the averaged rollout labels:
    $\alpha:=\sqrt{\log(4N/\delta)/(2m)}$. -/)]
noncomputable def noiseRadius (N m : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (Real.log (4 * N / δ) / (2 * m))

variable [MeasurableSpace Z]

@[blueprint "def:label-kernel"
  (statement := /-- A \emph{rollout-label kernel} for the target $Q$ on $\mathcal C$: a Markov
    kernel $K$ from query points to label vectors $(Y_1,\dots,Y_m)$ such that, for every query
    point $z\in\mathcal C$, the labels are independent under $K(z)$, take values in $[0,1]$
    almost surely and have mean $Q(z)$. This is the precise form of ``$m$ conditionally
    independent rollout labels with $\mathbb E[Y_j\mid Z]=Q(Z)$''. -/)]
structure IsLabelKernel {m : ℕ} (K : Kernel Z (Fin m → ℝ)) (Q : Z → ℝ) (C : Set Z) : Prop where
  /-- `K` is a Markov kernel. -/
  markov : IsMarkovKernel K
  /-- The labels are conditionally independent given the query point. -/
  indep : ∀ z ∈ C, iIndepFun (fun (j : Fin m) (y : Fin m → ℝ) => y j) (K z)
  /-- The labels take values in `[0, 1]`. -/
  range : ∀ z ∈ C, ∀ j, ∀ᵐ y ∂K z, y j ∈ Icc (0 : ℝ) 1
  /-- The labels have conditional mean `Q`. -/
  mean : ∀ z ∈ C, ∀ j, ∫ y, y j ∂K z = Q z

@[blueprint "def:sample-law"
  (statement := /-- The law of the sample: the $N$ pairs $(Z_i,(Y_{i,j})_j)$ are i.i.d., with
    $Z_i\sim q$ and $(Y_{i,j})_j\mid Z_i\sim K(Z_i)$, i.e.\ the product measure
    $(q\otimes K)^{\otimes N}$. -/)]
noncomputable def sampleLaw (q : Measure Z) {m : ℕ} (K : Kernel Z (Fin m → ℝ)) (N : ℕ) :
    Measure (Sample Z N m) :=
  Measure.pi fun _ : Fin N => q ⊗ₘ K

@[blueprint "def:local-mass"
  (statement := /-- The \emph{local mass lower bound}: $q(B(z,r))\ge c\,r^{d}$ for every
    $z\in\mathcal C$ and every $0<r\le r_0$. -/)]
def LocalMass [PseudoMetricSpace Z] (q : Measure Z) (C : Set Z) (c d r₀ : ℝ) : Prop :=
  ∀ z ∈ C, ∀ r : ℝ, 0 < r → r ≤ r₀ → ENNReal.ofReal (c * r ^ d) ≤ q (Metric.ball z r)

@[blueprint "def:depth-model"
  (statement := /-- The data of the depth-wise offline value-learning model at one remaining
    horizon: the concentration set $\mathcal C$, the hypothesis class $\mathcal H$, the
    exploration distribution $q$, the numbers $N$ of query points and $m$ of rollout labels
    per query, the label kernel $K$, the Lipschitz constants $L_Q,L_H$, the coverage constants
    $c,d$ and the scale $r_0$ below which the local mass bound holds, the confidence parameter
    $\delta$ and the optimization tolerance $\xi$ (the paper has $\xi=0$). -/)]
structure DepthModel (Z : Type*) [MeasurableSpace Z] where
  /-- The concentration set. -/
  C : Set Z
  /-- The hypothesis class. -/
  H : Set (Z → ℝ)
  /-- The exploration (data-query) distribution. -/
  q : Measure Z
  /-- The number of query points. -/
  N : ℕ
  /-- The number of rollout labels per query point. -/
  m : ℕ
  /-- The rollout-label kernel. -/
  K : Kernel Z (Fin m → ℝ)
  /-- The Lipschitz constant of the target. -/
  LQ : ℝ≥0
  /-- The Lipschitz constant of the hypothesis class. -/
  LH : ℝ≥0
  /-- The coverage constant. -/
  c : ℝ
  /-- The effective local dimension. -/
  d : ℝ
  /-- The scale below which the local mass lower bound holds. -/
  r₀ : ℝ
  /-- The confidence parameter. -/
  δ : ℝ
  /-- The tolerance of the minimax regression. -/
  ξ : ℝ

namespace DepthModel

variable (M : DepthModel Z)

@[blueprint "def:depth-law"
  (statement := /-- The law of the sample of a depth model, $(q\otimes K)^{\otimes N}$. -/)]
noncomputable def law : Measure (Sample Z M.N M.m) :=
  sampleLaw M.q M.K M.N

@[blueprint "eq:main-eps"
  (statement := /-- The value-estimation error of a depth model for the target $Q$:
    \[
      \varepsilon:=
      \inf_{h\in\mathcal H}\|h-Q\|_{L_\infty(\mathcal C)}
      + C_{\mathrm{cov}}(L_H+L_Q)\,c^{-1/d}
        \Bigl(\frac{\log(4N/\delta)}{N}\Bigr)^{1/d}
      + 2\sqrt{\frac{\log(4N/\delta)}{2m}}
      + \xi ,
    \]
    i.e.\ approximation error, coverage (geometry) error, rollout-label noise and optimization
    tolerance, with $C_{\mathrm{cov}}=4$. -/)]
noncomputable def eps (Q : Z → ℝ) : ℝ :=
  epsApp M.H Q M.C + (M.LH + M.LQ) * covRadius M.c M.d M.N M.δ
    + 2 * noiseRadius M.N M.m M.δ + M.ξ

@[blueprint "ass:main"
  (statement := /-- \emph{Depth-wise offline value-learning model} (one remaining horizon, for
    a target $Q$).
    \begin{enumerate}
    \item $Q$ is $L_Q$-Lipschitz on $\mathcal C$ with values in $[0,1]$, and every
      $h\in\mathcal H$ is $L_H$-Lipschitz on $\mathcal C$ with values in $[0,1]$.
    \item The exploration distribution $q$ is a probability measure with
      $q(\mathcal C^c)=0$ and $q(B(z,r))\ge c\,r^{d}$ for all $z\in\mathcal C$ and
      $0<r\le r_0$, where $c,d,r_0>0$.
    \item $K$ is a rollout-label kernel for $Q$ on $\mathcal C$.
    \item $N,m\ge 1$, $\delta\in(0,1)$, $\xi\ge 0$, and the sample is large enough for the
      mass bound to apply at the covering scale:
      $\eta\le 2r_0$ with $\eta$ the covering radius.
    \end{enumerate}
    The i.i.d.\ sampling of the queries and labels is expressed by the sample law
    $(q\otimes K)^{\otimes N}$, and the minimax regression by
    \texttt{IsApproxMinimax}. Compactness of $\mathcal C$ is not needed. -/)]
structure Valid [PseudoMetricSpace Z] (Q : Z → ℝ) : Prop where
  /-- The target is Lipschitz on the concentration set. -/
  lipQ : LipschitzOnWith M.LQ Q M.C
  /-- The target takes values in `[0, 1]` on the concentration set. -/
  rangeQ : ∀ z ∈ M.C, Q z ∈ Icc (0 : ℝ) 1
  /-- The hypotheses are Lipschitz on the concentration set. -/
  lipH : ∀ h ∈ M.H, LipschitzOnWith M.LH h M.C
  /-- The hypotheses take values in `[0, 1]` on the concentration set. -/
  rangeH : ∀ h ∈ M.H, ∀ z ∈ M.C, h z ∈ Icc (0 : ℝ) 1
  /-- The exploration distribution is a probability measure. -/
  prob : IsProbabilityMeasure M.q
  /-- The exploration distribution is supported on the concentration set. -/
  supp : M.q M.Cᶜ = 0
  /-- The local mass lower bound. -/
  mass : LocalMass M.q M.C M.c M.d M.r₀
  /-- The rollout labels. -/
  label : IsLabelKernel M.K Q M.C
  c_pos : 0 < M.c
  d_pos : 0 < M.d
  r₀_pos : 0 < M.r₀
  N_pos : 0 < M.N
  m_pos : 0 < M.m
  δ_pos : 0 < M.δ
  δ_lt_one : M.δ < 1
  ξ_nonneg : 0 ≤ M.ξ
  /-- The sample is large enough for the mass bound to apply at the covering scale. -/
  radius_le : covRadius M.c M.d M.N M.δ ≤ 2 * M.r₀

end DepthModel

end Regression

end LeanStatProve
