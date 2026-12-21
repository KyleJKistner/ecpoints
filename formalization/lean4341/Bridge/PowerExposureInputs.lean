import Bridge.CyclicSmith
import Bridge.HaarFiniteThree
import Bridge.PowerAssignedPlan

/-!
# Stability from the rank process and the arithmetic switch tests

Only the separate cyclic moment conclusion uses an external moment bound.
For the other two conclusions the conductor sieve, realization comparison
and tail transfer are all discharged here.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000

namespace ECPoints.Conductor.HaarFinite
open ECPoints.Statement ECPoints.Curve ECPoints.Global.RelativeVariety
open ECPoints.CyclicRank ECPoints.Conductor.Primitive Fields
open scoped Classical Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
  (hG : IsPGroup p.val G)

structure ExposureInputs (G : Type) [CommGroup G] [Fintype G] : Prop where
  counts : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))),
    Function.Surjective ℓ → Counts E p k ℓ ∨ AssignedCounts E p k ℓ
  switches : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))),
    Function.Surjective ℓ → ∀ d m, ∃ n ≥ m, ElementaryInput ℓ (family E p k hp ℓ) d n

include hi hG in
theorem stability_of_exposure (a : ExposureInputs E p hp G) :
    TheoremSimultaneousStability E p G ∧ RealizedJoint E p G := by
  have s := Tame.marked_sieve G p hp hG
  have law : CanonicalJoint E p hp G := by
    intro k ℓ hℓ
    refine jointAt_of_arrays E p hp s.kw s.nonempty k ℓ (family E p k hp ℓ) ?_ ?_
    · rcases a.counts k ℓ hℓ with c | c
      · exact tight_of_counts E p k hp hi ℓ c
      · exact tight_of_assigned E p k hp hi hG ℓ c
    · intro d m
      obtain ⟨n,hn,tests⟩ := a.switches k ℓ hℓ d m
      exact ⟨n,hn,quotient_arrayInput_of_elementary ℓ (family E p k hp ℓ) d n hp tests⟩
  exact ⟨stable_of_canonical E p hp hi hG s law,(canonical_iff_realized E p hp).mp law⟩

include hi hG in
theorem exposure_slice (a : ExposureInputs E p hp G)
    (moments : Nonempty (G ≃* Multiplicative (ZMod p.val)) →
      SignedMoments E p ∨ (ConductorDiscriminant p ∧ SmithRank E p)) :
    TheoremSimultaneousStability E p G ∧
    (Nonempty (G ≃* Multiplicative (ZMod p.val)) → TheoremCyclicExpMoments E p) ∧
    RealizedJoint E p G := by
  obtain ⟨stab,law⟩ := stability_of_exposure E p hp hi hG a
  refine ⟨stab,fun e => cyclic_of_stable E p (Tame.marked_sieve G p hp hG) stab e ?_,law⟩
  rcases moments e with h | ⟨f,h⟩
  · exact bound_of_signed E p hp hi h
  · exact cyclic_of_smith E p hp f h

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.stability_of_exposure
#print axioms ECPoints.Conductor.HaarFinite.exposure_slice
