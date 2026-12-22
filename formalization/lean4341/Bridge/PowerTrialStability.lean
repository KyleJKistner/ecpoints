import Bridge.PowerTrialUniformity
import Bridge.CommonHistoryAdaptiveStability
import Bridge.PowerReplacementCommonClass
import Bridge.PowerReplacementCommonTight

/-!
# Simultaneous stability from a prime estimate

One law at each fixed degree suffices. There is no requested uniformity
of constants in the degree. The cap for a grid is fixed before choosing
its trial multiplicity and the cutoff for the marked sample.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 7600

namespace ECPoints.Conductor.HaarFinite
open ECPoints.Statement ECPoints.Curve ECPoints.Global.RelativeVariety
open ECPoints.CyclicRank ECPoints.Conductor.Primitive Fields
open ECPoints.Exclusion ECPoints.Curve.Sampling.Moments.Counts.Tilt
open scoped Classical Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
  (hG : IsPGroup p.val G)


def AllIdealLaws : Prop := ∀ D : ℕ, 2 ≤ D → Nonempty (IdealLaw D)
def AllClassLaws : Prop := ∀ D : ℕ, 2 ≤ D → Nonempty (RationalLaw D)

theorem AllClassLaws.ideals (primes : AllClassLaws) : AllIdealLaws := by
  intro D hD
  obtain ⟨W⟩ := primes D hD
  obtain ⟨A,_⟩ := PrimeIdeals.Scalar.class_law W
  exact ⟨A⟩

include hp hi hG in
theorem switches_of_ideals (primes : AllIdealLaws) : MarkedSwitchTests E p hp G :=
  PreparedEstimates.switches E p hp hG (ECPoints.Exclusion.Pair.Sites.prepared E p hp hi hG primes)

include hp hi hG in
theorem stability_of_ideals (primes : AllIdealLaws) :
    TheoremSimultaneousStability E p G ∧ RealizedJoint E p G := by
  obtain ⟨W⟩ := primes (Degree.bound E p (Nat.card G))
    ((le_max_left 2 _).trans (le_max_left _ _))
  exact stability_of_tight_tests E p hp hi hG
    (fun k ℓ hℓ => Degree.uniform_ideal p k ℓ E hp hG hℓ hi le_rfl W)
    (switches_of_ideals E p hp hi hG primes)

include hp hi hG in
theorem stability_of_classes (primes : AllClassLaws) :
    TheoremSimultaneousStability E p G ∧ RealizedJoint E p G :=
  stability_of_ideals E p hp hi hG primes.ideals

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.switches_of_ideals
#print axioms ECPoints.Conductor.HaarFinite.stability_of_ideals
#print axioms ECPoints.Conductor.HaarFinite.stability_of_classes
