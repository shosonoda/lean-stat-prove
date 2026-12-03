import LeanStatProve.Hier.Setting.Context

/-!
# Blocks drawn from an arbitrary distribution of block types (definitions)

In `LeanStatProve.Hier.Setting.Context` the block types of a theorem are uniform on the
finite set `J` and probabilities are uniform counting (`frac`). Here the block types are
independent draws from an arbitrary probability vector `p` on `J` (for example a
heavy-tailed, Zipf-like distribution of lemmas), and probabilities are weighted sums.

* `wprob w q`: the total weight `∑ a, w a · 1[q a]` of a predicate `q` under a weight
  function `w` on a finite type (a probability when `w` is a probability vector, `IsPMF`).
* `uniformWeight α`: the uniform weight `1 / |α|`.
* `prodWeight u v`: the product weight `u a · v b` on `α × β` (independent components).
* `piWeight w`: the product weight `∏ i, w (f i)` on `ι → α` (i.i.d. coordinates).
* `thmWeight p`, `sampleWeight p`: the weights of a theorem `x : Fin m → J` and of a
  training sample `xs : Fin N → Fin m → J` whose block types are i.i.d. from `p`.
* `renyiTwo p`: the Rényi entropy of order `2`, `-log ∑ j, p j ^ 2`.

This module contains definitions only.
-/

namespace LeanStatProve.Hier

open Classical in
@[blueprint "def:wprob"
  (statement := /-- For a weight function $w:\alpha\to\mathbb R$ on a finite type and a
    predicate $q$ on $\alpha$,
    \[
      \mathrm{wprob}_w(q):=\sum_{a\in\alpha}w(a)\,\mathbf 1[q(a)] .
    \]
    If $w$ is a probability vector this is the probability of $q$ under $w$. -/)]
noncomputable def wprob {α : Type*} [Fintype α] (w : α → ℝ) (q : α → Prop) : ℝ :=
  ∑ a, if q a then w a else 0

@[blueprint "def:uniform-weight"
  (statement := /-- The \emph{uniform weight} on a finite type $\alpha$:
    $w(a)=1/|\alpha|$ for every $a$. For the type $\mathcal A^{\mathcal J}$ of rule tables
    this is $1/K^{n}$, $K=|\mathcal A|$, $n=|\mathcal J|$. -/)]
noncomputable def uniformWeight (α : Type*) [Fintype α] (_a : α) : ℝ :=
  1 / (Fintype.card α : ℝ)

@[blueprint "def:prod-weight"
  (statement := /-- The \emph{product weight} of $u:\alpha\to\mathbb R$ and
    $v:\beta\to\mathbb R$ on $\alpha\times\beta$: $(u\otimes v)(a,b):=u(a)\,v(b)$
    (independent components). -/)]
def prodWeight {α β : Type*} (u : α → ℝ) (v : β → ℝ) (c : α × β) : ℝ :=
  u c.1 * v c.2

@[blueprint "def:pi-weight"
  (statement := /-- The \emph{i.i.d.\ product weight} of $w:\alpha\to\mathbb R$ on
    $\alpha^{\iota}$ for a finite index type $\iota$:
    $w^{\otimes\iota}(f):=\prod_{i\in\iota}w(f_i)$. -/)]
def piWeight {α ι : Type*} [Fintype ι] (w : α → ℝ) (f : ι → α) : ℝ :=
  ∏ i, w (f i)

variable {J : Type*}

@[blueprint "def:thm-weight"
  (statement := /-- The weight of a theorem $x=(x_0,\dots,x_{m-1})\in\mathcal J^m$ whose
    block types are independent draws from $p$: $\prod_{i<m}p(x_i)$. -/)]
def thmWeight {m : ℕ} (p : J → ℝ) (x : Fin m → J) : ℝ :=
  ∏ i, p (x i)

@[blueprint "def:sample-weight"
  (statement := /-- The weight of a training sample
    $(x^{(1)},\dots,x^{(N)})\in(\mathcal J^m)^N$ of $N$ independent theorems whose block
    types are independent draws from $p$: $\prod_{n<N}\prod_{i<m}p(x^{(n)}_i)$. -/)]
def sampleWeight {m N : ℕ} (p : J → ℝ) (xs : Fin N → Fin m → J) : ℝ :=
  ∏ n, ∏ i, p (xs n i)

@[blueprint "def:renyi-two"
  (statement := /-- The \emph{R\'enyi entropy of order $2$} (collision entropy) of a
    probability vector $p$ on a finite set:
    $H_2(p):=-\log\sum_{j}p(j)^2$. The sum $\sum_j p(j)^2$ is the \emph{collision
    probability}: the probability that two independent draws from $p$ coincide. -/)]
noncomputable def renyiTwo [Fintype J] (p : J → ℝ) : ℝ :=
  -Real.log (∑ j, p j ^ 2)

end LeanStatProve.Hier
