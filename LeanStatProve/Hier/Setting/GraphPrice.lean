import LeanStatProve.Hier.Setting.Context

/-!
# Pricing the prediction of the decomposition (definitions)

In `LeanStatProve.Hier.Setting.Context` a theorem is a list `x : Fin m → J` of blocks, and
the decomposition into blocks is visible to the hierarchical prover for free. Here theorem
statements are opaque tokens `y` of a finite type `Y`, and the teacher's decomposition is a
hidden bijection `dec : Y ≃ (Fin m → J)`. The hierarchical prover has to predict the
decomposition ("proof graph") of the test statement with a graph predictor learned from the
training statements and their decompositions.

* `GraphRealizable`, `GraphConsistent`: a graph-predictor class `g : ι → Y → (Fin m → J)`
  that contains the teacher's decomposition, and a selection rule `pick` that returns a
  predictor agreeing with the teacher on all training statements.
* `GraphHierSucc`: the success event of the block-local exact-match prover that uses the
  learned graph predictor (the predicted decomposition of the test statement is right, and
  every block of it was seen in training).
* `FlatTokenSucc`: the success event of a flat exact-match prover on opaque statements.

Probabilities are with respect to the uniform distribution on finite types (`frac`).

This module contains definitions only.
-/

namespace LeanStatProve.Hier

variable {Y J A ι : Type*}

@[blueprint "def:graph-realizable"
  (statement := /-- A \emph{graph-predictor class} is a family
    $g=(g_i)_{i\in\iota}$ of maps $g_i:\mathcal Y\to\mathcal J^m$ indexed by a finite set
    $\iota$; $g_i(y)$ is the decomposition into $m$ blocks that the predictor $i$ proposes
    for the statement $y$. The class is \emph{realizable} for the teacher's decomposition
    $\mathrm{dec}:\mathcal Y\to\mathcal J^m$ if $g_{i_0}=\mathrm{dec}$ for some
    $i_0\in\iota$. -/)]
def GraphRealizable {m : ℕ} (g : ι → Y → Fin m → J) (dec : Y ≃ (Fin m → J)) : Prop :=
  ∃ i₀, g i₀ = ⇑dec

@[blueprint "def:graph-consistent"
  (statement := /-- A selection rule $\mathrm{pick}:\mathcal Y^N\to\iota$ is
    \emph{consistent} if the predictor it returns reproduces the teacher's decomposition of
    every training statement:
    $g_{\mathrm{pick}(y_1,\dots,y_N)}(y_n)=\mathrm{dec}(y_n)$ for all training samples
    $(y_1,\dots,y_N)$ and all $n$. (The training data are the statements $y_n$ together
    with their decompositions $\mathrm{dec}(y_n)$.) -/)]
def GraphConsistent {m N : ℕ} (g : ι → Y → Fin m → J) (dec : Y ≃ (Fin m → J))
    (pick : (Fin N → Y) → ι) : Prop :=
  ∀ (ys : Fin N → Y) (n : Fin N), g (pick ys) (ys n) = dec (ys n)

@[blueprint "def:graph-hier-succ"
  (statement := /-- The success event of the \emph{block-local exact-match prover with a
    learned graph predictor}: on the training statements $y_1,\dots,y_N$ and the test
    statement $y$,
    \begin{enumerate}
      \item the predicted decomposition of the test statement is the teacher's,
        $g_{\mathrm{pick}(y_1,\dots,y_N)}(y)=\mathrm{dec}(y)$, and
      \item every block type of $\mathrm{dec}(y)$ occurs in the decomposition
        $\mathrm{dec}(y_n)$ of some training statement (the event
        \texttt{HierExactSucc}).
    \end{enumerate}
    On this event the prover that memorizes the teacher's action for each block type it has
    seen replays a complete proof of $y$. -/)]
def GraphHierSucc {m N : ℕ} (g : ι → Y → Fin m → J) (pick : (Fin N → Y) → ι)
    (dec : Y ≃ (Fin m → J)) (ys : Fin N → Y) (y : Y) : Prop :=
  g (pick ys) y = dec y ∧ HierExactSucc (fun n => dec (ys n)) (dec y)

@[blueprint "def:flat-token-succ"
  (statement := /-- An upper bound on the success event of a \emph{flat exact-match prover
    on opaque statements} with default lists $d$, for $m\ge 1$. The initial state of the
    prover on the test statement $y$ is the token $y$ itself. If $y$ is one of the training
    statements, the prover knows the teacher's first action. Otherwise the actions it tries
    form a list $d(y)$ that depends on the statement only, and it makes the first step only
    if $\theta(\mathrm{dec}(y)_0)\in d(y)$, where $\theta$ is the hidden rule table and
    $\mathrm{dec}(y)_0$ the first block of $y$. -/)]
def FlatTokenSucc {m N : ℕ} (d : Y → Finset A) (θ : J → A) (dec : Y ≃ (Fin m → J))
    (hm : 0 < m) (ys : Fin N → Y) (y : Y) : Prop :=
  (∃ n, ys n = y) ∨ θ (dec y ⟨0, hm⟩) ∈ d y

end LeanStatProve.Hier
