import LeanStatProve.Hier.Setting.GoalSystem

/-!
# High-level certificates, unfolding and decision counts (definitions)

Definitions of the appendices *Details on High-Level Structures* and *Concrete Example on How
to Count High- and Low-Level Decisions* of the paper.

* `BlockCert A n`: a high-level certificate with `n` blocks listed in dependency order. The
  local script of block `v` is a word over the low-level actions and the calls of earlier
  blocks; the calls are the edges of the proof DAG, and acyclicity is built into the types.
* `BlockCert.unf`: the unfolding, which replaces every call by the unfolded word of the
  called block; `BlockCert.flatLen` is its length (the paper's `L_flat`).
* `BlockCert.nLow`, `BlockCert.nCall`, `BlockCert.lowCount`, `BlockCert.callCount`,
  `BlockCert.blockCount`: the decision counts of the hierarchical representation, in which
  every block is counted once (the paper's `L_lo` and `L_hi`).
* `GoalSystem.localSystem`: the local verifier of a block, in which a call discharges the
  first open goal when it is the interface of the called block.
* `LocallyValid`: the local script of a block passes the local verifier check.
* `cutCert`, `cutGoal`: the certificate of the cut-elimination family and its interfaces.

This module contains definitions only; the theorems are in `LeanStatProve.Hier.Unfold`.
-/

namespace LeanStatProve.Hier

@[blueprint "def:app-hilevel-dag"
  (statement := /-- A \emph{high-level certificate} with $n$ blocks over the low-level
    actions $\mathcal A_{\mathrm{lo}}$. The blocks $V=\{0,\dots,n-1\}$ are listed in
    dependency order, and the block $v$ carries a \emph{local script}
    \[
      c_v\in\bigl(\mathcal A_{\mathrm{lo}}\sqcup\{\operatorname{call}(w):w<v\}\bigr)^{*},
    \]
    a finite word of low-level actions and of calls of earlier blocks. The edges of the
    high-level proof DAG are the calls, $v\to w$ iff $\operatorname{call}(w)$ occurs in $c_v$;
    the DAG is acyclic because a block only calls blocks listed before it. The root is chosen
    later: the certificate of a root $r$ consists of the blocks $v\le r$. The interfaces
    $\lambda:V\to\mathcal G$ are given separately. -/)]
structure BlockCert (A : Type*) (n : ℕ) where
  /-- The local script of block `v`: `Sum.inl a` is the low-level action `a`, and `Sum.inr w`
  is a call of the earlier block `w`. -/
  script : (v : Fin n) → List (A ⊕ Fin v)

namespace BlockCert

variable {A : Type*} {n : ℕ}

@[blueprint "def:app-unfolding"
  (statement := /-- The \emph{unfolding} $\operatorname{Unf}(v)\in\mathcal A_{\mathrm{lo}}^{*}$
    of the block $v$ of a high-level certificate, defined by recursion along the dependency
    order: in the local script $c_v$ every low-level action is kept and every symbol
    $\operatorname{call}(w)$ is replaced by the already unfolded word $\operatorname{Unf}(w)$.
    The unfolding of the certificate is the unfolded word of its root block. -/)]
def unf (C : BlockCert A n) (v : Fin n) : List A :=
  (C.script v).flatMap (Sum.elim (fun a => [a]) fun w => C.unf (Fin.castLE v.is_lt.le w))
termination_by v.val
decreasing_by exact w.is_lt

@[blueprint "def:cert-flat-len"
  (statement := /-- The \emph{flat length} $L_{\mathrm{flat}}(v):=|\operatorname{Unf}(v)|$ of
    a block: the number of low-level decisions of the unfolded proof, in which a block is
    paid for at every occurrence. -/)]
def flatLen (C : BlockCert A n) (v : Fin n) : ℕ :=
  (C.unf v).length

@[blueprint "def:cert-lows"
  (statement := /-- The low-level actions occurring in the local script $c_v$ of a block, in
    order. -/)]
def lows (C : BlockCert A n) (v : Fin n) : List A :=
  (C.script v).filterMap Sum.getLeft?

@[blueprint "def:cert-calls"
  (statement := /-- The calls occurring in the local script $c_v$ of a block, in order and
    with multiplicity. The children of $v$ in the high-level proof DAG are the blocks of
    this list. -/)]
def calls (C : BlockCert A n) (v : Fin n) : List (Fin v) :=
  (C.script v).filterMap Sum.getRight?

@[blueprint "def:cert-n-low"
  (statement := /-- The number of low-level symbols of the local script of a block. -/)]
def nLow (C : BlockCert A n) (v : Fin n) : ℕ :=
  (C.lows v).length

@[blueprint "def:cert-n-call"
  (statement := /-- The number of calls in the local script of a block. -/)]
def nCall (C : BlockCert A n) (v : Fin n) : ℕ :=
  (C.calls v).length

@[blueprint "def:cert-low-count"
  (statement := /-- The \emph{low-level decision count} of the certificate with root $r$:
    $L_{\mathrm{lo}}(r):=\sum_{v\le r}n_{\mathrm{lo}}(v)$, the number of low-level symbols of
    the local scripts, every block being counted once. -/)]
def lowCount (C : BlockCert A n) (r : Fin n) : ℕ :=
  ∑ v ∈ Finset.Iic r, C.nLow v

@[blueprint "def:cert-call-count"
  (statement := /-- The \emph{number of calls} of the certificate with root $r$:
    $\sum_{v\le r}n_{\mathrm{call}}(v)$, every block being counted once. -/)]
def callCount (C : BlockCert A n) (r : Fin n) : ℕ :=
  ∑ v ∈ Finset.Iic r, C.nCall v

@[blueprint "def:cert-block-count"
  (statement := /-- The \emph{number of blocks} $r+1$ of the certificate with root $r$. This
    is the high-level decision count $L_{\mathrm{hi}}$ in the convention of one decision
    (a block-closing action) per block. -/)]
def blockCount (_C : BlockCert A n) (r : Fin n) : ℕ :=
  r + 1

end BlockCert

namespace GoalSystem

variable {G A : Type*}

/-- The transition of the local verifier: a low-level action is applied to the first open
goal as in the flat system; the call of `w` discharges the first open goal if it is the
interface `iface w` of the called block, and fails otherwise. -/
def localStep [DecidableEq G] (Γ : GoalSystem G A) {K : Type*} (iface : K → G)
    (x : Option (List G)) : A ⊕ K → Option (List G)
  | Sum.inl a => Γ.flatStep x a
  | Sum.inr w =>
    match x with
    | some (g :: rest) => if g = iface w then some rest else none
    | _ => none

@[blueprint "def:local-system"
  (statement := /-- The \emph{local verifier} of a goal system relative to callable blocks
    $w\in K$ with interfaces $\lambda(w)\in\mathcal G$. It is the verifier system on stacks
    of open goals whose actions are the low-level actions and the symbols
    $\operatorname{call}(w)$: a low-level action acts on the first open goal as in the flat
    system, and $\operatorname{call}(w)$ discharges the first open goal if it equals
    $\lambda(w)$ (the called block is treated as an available lemma) and fails otherwise.
    The solved state is the empty stack. -/)]
def localSystem [DecidableEq G] (Γ : GoalSystem G A) {K : Type*} (iface : K → G) :
    VerifierSystem (Option (List G)) (A ⊕ K) where
  step := Γ.localStep iface
  solved := {some []}

end GoalSystem

@[blueprint "def:app-local-cert"
  (statement := /-- \emph{Local block certificates.} Given block interfaces
    $\lambda:V\to\mathcal G$, the block $v$ of a high-level certificate is \emph{locally
    valid} ($c_v\in\mathsf{LCert}(v)$) if its local script passes the local verifier check:
    the run of $c_v$ in the local verifier from the single open goal $\lambda(v)$, each call
    $\operatorname{call}(w)$ being treated as a solved subgoal with interface $\lambda(w)$,
    ends in the empty stack. -/)]
def LocallyValid {G A : Type*} [DecidableEq G] (Γ : GoalSystem G A) {n : ℕ}
    (goalOf : Fin n → G) (C : BlockCert A n) (v : Fin n) : Prop :=
  (Γ.localSystem fun w : Fin v => goalOf (Fin.castLE v.is_lt.le w)).run (some [goalOf v])
    (C.script v) = some []

/-! ### The certificate of the cut-elimination family -/

@[blueprint "ex:app-hilevel-cut"
  (statement := /-- \emph{The high-level certificate of the cut family.} For a chain with
    $\ell=\ell'+1$ links and depth $d$ there are $d+1$ blocks $v_0,\dots,v_d$ with edges
    $v_d\to v_{d-1}\to\cdots\to v_0$. The local script of $v_0$ is the chain proof $\pi_Y$ of
    $B$, i.e.\ $\ell$ backward implication steps. For $j\ge 1$ the local script of $v_j$ is
    one conjunction step followed by two calls of $v_{j-1}$ (in backward proof order: split
    $B^{(j)}=B^{(j-1)}\wedge B^{(j-1)}$, then discharge both components by the block
    $v_{j-1}$). For $d=2$ these are the blocks $y,z,x$ of the paper. -/)]
def cutCert (ℓ' d : ℕ) : BlockCert CutAct (d + 1) where
  script
    | ⟨0, _⟩ => List.replicate (ℓ' + 1) (Sum.inl CutAct.apply)
    | ⟨j + 1, _⟩ => [Sum.inl CutAct.split, Sum.inr (Fin.last j), Sum.inr (Fin.last j)]

@[blueprint "def:cut-cert-goal"
  (statement := /-- The interfaces of the certificate of the cut family:
    $\lambda(v_j):=B^{(j)}$ for $j=0,\dots,d$. -/)]
def cutGoal (ℓ' d : ℕ) (j : Fin (d + 1)) : Fm :=
  conjPow ℓ' j

end LeanStatProve.Hier
