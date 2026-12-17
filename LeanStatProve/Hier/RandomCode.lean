import LeanStatProve.Hier.InlinedSeparation
import LeanStatProve.Hier.LogLoss

/-!
# Random codes make every learner permutation-equivariant

The lower bounds for opaque representations hold for permutation-equivariant learners. If the
values of the representation are shown through a uniformly random code (a permutation of the
finite set of values, the same for the training data and the queries, and unknown to the learner),
then every learner, whatever its architecture, becomes permutation-equivariant in distribution.

* `coded`: the learner that sees the values through a code.
* `uniformCode`: the uniform distribution on the codes.
* `isRandomEquivariant_coded`, `isLawEquivariant_coded`: equivariance of the coded learner, for
  learners that return lists and for learners that return probability vectors.
* `coded_opaque_threshold`: hence every learner that sees opaque goals through a random code needs
  `(1 - δ - B / K) n ^ d` training theorems.
-/

open MeasureTheory

namespace LeanStatProve.Hier

variable {J A R Y V Ω : Type*}

@[blueprint "def:coded-learner"
  (statement := /-- Let $L_\omega(D,z)$ be a randomized learner and $\sigma$ a permutation of the
    values of the representation (a \emph{code}). The \emph{coded learner} sees every value
    through the code: $L'_{(\sigma,\omega)}(D,z)=L_\omega(\sigma D,\sigma z)$. -/)]
def coded (L : Ω → Multiset (R × Y) → R → V) (p : Equiv.Perm R × Ω) (D : Multiset (R × Y))
    (z : R) : V :=
  L p.2 (D.map (Prod.map p.1 id)) (p.1 z)

/-- Renaming the values and then coding them is coding them by the product of the permutations. -/
theorem coded_map (L : Ω → Multiset (R × Y) → R → V) (σ : Equiv.Perm R)
    (p : Equiv.Perm R × Ω) (D : Multiset (R × Y)) (z : R) :
    coded L p (D.map (Prod.map σ id)) (σ z) = coded L (p.1 * σ, p.2) D z := by
  simp only [coded, Multiset.map_map, Equiv.Perm.coe_mul, Function.comp_apply]
  rfl

section Uniform

variable [Finite R] [MeasurableSpace (Equiv.Perm R)] [DiscreteMeasurableSpace (Equiv.Perm R)]

@[blueprint "def:uniform-code"
  (statement := /-- The uniform distribution on the permutations of a finite set of values. -/)]
noncomputable def uniformCode (R : Type*) [MeasurableSpace (Equiv.Perm R)] :
    Measure (Equiv.Perm R) :=
  ProbabilityTheory.uniformOn Set.univ

instance : IsProbabilityMeasure (uniformCode R) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- The uniform distribution on the codes is invariant under multiplication. -/
theorem measurePreserving_uniformCode (σ : Equiv.Perm R) :
    MeasurePreserving (fun τ : Equiv.Perm R => τ * σ) (uniformCode R) (uniformCode R) := by
  have := Fintype.ofFinite (Equiv.Perm R)
  refine ⟨measurable_of_finite _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs, uniformCode,
    ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ]
  congr 1
  rw [Measure.count_apply (MeasurableSet.of_discrete), Measure.count_apply hs]
  congr 1
  exact Set.encard_preimage_of_bijective (Equiv.mulRight σ).bijective s

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Random codes, learners that return lists.** -/
@[blueprint "thm:random-code"
  (statement := /-- Let $L$ be any randomized learner whose answers are random variables, and let
    the values of the representation be shown through a code $\sigma$ that is uniformly random and
    independent of the randomness of $L$. Then the coded learner is permutation-equivariant. -/)]
theorem isRandomEquivariant_coded {L : Ω → Multiset (R × A) → R → Finset A}
    (hL : ∀ D z Λ, MeasurableSet {ω | L ω D z = Λ}) :
    IsRandomEquivariant ((uniformCode R).prod P) (coded L) := by
  have hm : ∀ D z Λ, MeasurableSet {p | coded L p D z = Λ} := by
    intro D z Λ
    have h : {p | coded L p D z = Λ} =
        ⋃ τ : Equiv.Perm R, {τ} ×ˢ {ω | L ω (D.map (Prod.map τ id)) (τ z) = Λ} := by
      ext ⟨τ, ω⟩
      simp [coded]
    rw [h]
    exact MeasurableSet.iUnion fun τ => (MeasurableSet.singleton τ).prod (hL _ _ _)
  refine ⟨hm, fun σ D z Λ => ?_⟩
  /-- The map $(\tau,\omega)\mapsto(\tau\sigma,\omega)$ preserves the distribution. -/
  have h := (measurePreserving_uniformCode σ).prod (MeasurePreserving.id P)
  rw [← h.measure_preimage (hm D z Λ).nullMeasurableSet]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, coded_map]
  rfl

/-- **Random codes, learners that return probability vectors.** -/
@[blueprint "thm:random-code-law"
  (statement := /-- The same for learners that return a vector indexed by a finite set: shown
    through a uniformly random code, every such learner is permutation-equivariant in
    distribution. -/)]
theorem isLawEquivariant_coded [Finite A] {L : Ω → Multiset (R × Y) → R → A → ℝ}
    (hL : ∀ D z, Measurable fun ω => L ω D z) :
    IsLawEquivariant ((uniformCode R).prod P) (coded L) := by
  have hm : ∀ D z, Measurable fun p => coded L p D z := fun D z =>
    measurable_from_prod_countable_right fun τ => hL (D.map (Prod.map τ id)) (τ z)
  refine ⟨hm, fun σ D z => ?_⟩
  have h := (measurePreserving_uniformCode σ).prod (MeasurePreserving.id P)
  conv_rhs => rw [← h.map_eq, Measure.map_map (hm D z) h.measurable]
  congr 1
  ext1 p
  exact coded_map L σ p D z

/-- **The lower bound for every learner that sees the goals through a random code.** -/
@[blueprint "thm:coded-opaque-threshold"
  (statement := /-- Let the theorems be uniform, the rule table balanced and the representation
    opaque with finitely many values. Let $L$ be \emph{any} randomized learner with lists of at
    most $B$ actions that sees the values of the representation through a uniformly random code.
    For success probability $1-\delta$ it needs $N\ge(1-\delta-\frac BK)\,n^d$ training
    theorems. -/)]
theorem coded_opaque_threshold [Fintype J] [Nonempty J] [Fintype A]
    [Nonempty A] [DecidableEq A] {c : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (N : ℕ)
    {φ : Node c d → (Fin d → J) → R} (hφ : IsOpaque φ)
    {L : Ω → Multiset (R × A) → R → Finset A} (hL : ∀ D z Λ, MeasurableSet {ω | L ω D z = Λ})
    {B : ℕ} (hB : ∀ ω D z, (L ω D z).card ≤ B) {θ : J → A} (hθ : IsBalanced θ) {δ : ℝ}
    (hs : 1 - δ ≤
      succProb ((uniformCode R).prod P) (uniformWeight (Fin d → J)) N φ (coded L) θ) :
    (1 - δ - B / (Fintype.card A : ℝ)) * (Fintype.card J : ℝ) ^ d ≤ N := by
  classical
  exact opaque_threshold hd N hφ (isRandomEquivariant_coded hL) (fun p _ _ => hB p.2 _ _) hθ hs

end Uniform

end LeanStatProve.Hier
