import Bridge.HaarFiniteFamily
import Bridge.HaarFiniteQuotient
import Bridge.HaarFiniteSlice
import Bridge.GeometricStability

/-!
# The geometric cyclotomic family on the original marked sample

The module action in this formulation is realized by inverse rotation
(see Global.RelativeVariety.action). Each estimate is required only for
that fixed family and each projection separately. No independence between
different projections is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 9500

namespace ECPoints.Conductor.HaarFinite
open Filter Topology MeasureTheory Function
open ECPoints.Statement ECPoints.Curve ECPoints.CyclicRank ECPoints.Global.RelativeVariety
open scoped Classical Fin.CommRing

variable {G : Type} [CommGroup G] [Fintype G]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)

/-- The local-profile and module law for the canonical geometric twists. -/
def CanonicalJoint (G : Type) [CommGroup G] [Fintype G] : Prop :=
  ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))),
    Surjective ℓ → JointAt ℓ (family E p k hp ℓ)

/-- A check on quantifiers. The earlier universal statement entails this one. -/
theorem canonical_of_universal (h : TheoremJointHaar E p G) :
    CanonicalJoint E p hp G :=
  fun k ℓ hℓ => joint_iff_all_families.mp h k ℓ hℓ (family E p k hp ℓ)

include hp in
/-- A dimension cutoff and finite switch arrays at cofinal precisions
suffice for the full law of one fixed family. -/
theorem jointAt_of_arrays
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
    (hTight : TightAt ℓ twist)
    (hArrays : ∀ d m, ∃ n ≥ m,
      letI := quotientGroup p k d n
      ArrayInput ℓ twist (quotientCodes p k d n)) :
    JointAt ℓ twist := by
  refine jointAt_of_finite_precision ℓ twist hKW hNE
    (twist_finite E p k ℓ twist) hTight ?_ ?_
  · intro μ hμ d ε hε
    have h := tendsto_measure_not_killedByPiPow_zero p k d hp (μ d) (hμ d).1 (hμ d).2
    exact (h.eventually (Iio_mem_nhds hε)).exists
  · intro μ hμ d m ε hε
    let : TopologicalSpace (CycloRing p k) := cycloTopology p k
    let : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    obtain ⟨n, hmn, hx⟩ := hArrays d m
    let := quotientGroup p k d n
    filter_upwards [markedFourierEstimate_of_arrays ℓ twist (quotientCodes p k d n) hKW hx ε hε] with X hX
    have hS := markedSpace_finite hKW X
    exact finite_precision_of_markedEstimate_ge ℓ twist hmn (quotientCodes p k d n)
      (quotient_uniform p k d n (μ d) (hμ d)) hS
      (MarkedFourierEstimate.markedEstimate ℓ twist hS hX)

include hp in
/-- A dimension cutoff and mixed differences at cofinal precisions
suffice for the full law of one fixed family. -/
theorem jointAt_of_mixed
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
    (hTight : TightAt ℓ twist)
    (hMixed : ∀ d m, ∃ n ≥ m, QuotientMixedInput ℓ twist d n) :
    JointAt ℓ twist := by
  refine jointAt_of_arrays E p hp hKW hNE k ℓ twist hTight ?_
  intro d m
  obtain ⟨n,hmn,hx⟩ := hMixed d m
  exact ⟨n,hmn,quotient_arrayInput_of_mixed ℓ twist d n hx⟩

/-- The geometric joint law alone supplies every cyclic torsion test. -/
theorem stable_of_canonical
    (hi : (residual E p).IsIrreducible) (hGp : IsPGroup p.val G)
    (hSieve : ConductorSieveHyp G) (hJoint : CanonicalJoint E p hp G) :
    TheoremSimultaneousStability E p G := by
  apply stability_of_geometric E p hp hi hGp hSieve
  intro k ℓ hℓ
  apply torsion_of_jointAt (projection p k ℓ) (family E p k hp (projection p k ℓ))
    hSieve.kw hSieve.nonempty (hJoint k _ (projection_onto p k ℓ hℓ))
    (skewHermHaar p k) (skewHermHaar_spec p k)
  intro d
  exact measure_exists_killedByPiPow_eq_one p k d hp (skewHermHaar p k d)
    (skewHermHaar_spec p k d).1 (skewHermHaar_spec p k d).2

/-- The fixed-group version with an explicit geometric action. -/
theorem canonical_slice
    (hi : (residual E p).IsIrreducible) (hGp : IsPGroup p.val G)
    (hSieve : ConductorSieveHyp G)
    (hTight : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))),
      Surjective ℓ → TightAt ℓ (family E p k hp ℓ))
    (hMixed : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))),
      Surjective ℓ → ∀ d m, ∃ n ≥ m, QuotientMixedInput ℓ (family E p k hp ℓ) d n)
    (hCpBound : Nonempty (G ≃* Multiplicative (ZMod p.val)) → CyclicBound E p) :
    TheoremSimultaneousStability E p G ∧
    (Nonempty (G ≃* Multiplicative (ZMod p.val)) → TheoremCyclicExpMoments E p) ∧
    CanonicalJoint E p hp G := by
  have hJoint : CanonicalJoint E p hp G := fun k ℓ hℓ =>
    jointAt_of_mixed E p hp hSieve.kw hSieve.nonempty k ℓ (family E p k hp ℓ)
      (hTight k ℓ hℓ) (hMixed k ℓ hℓ)
  have hStab := stable_of_canonical E p hp hi hGp hSieve hJoint
  exact ⟨hStab, fun he => cyclic_of_stable E p hSieve hStab he (hCpBound he), hJoint⟩

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.canonical_of_universal
#print axioms ECPoints.Conductor.HaarFinite.jointAt_of_mixed
#print axioms ECPoints.Conductor.HaarFinite.stable_of_canonical
#print axioms ECPoints.Conductor.HaarFinite.canonical_slice
