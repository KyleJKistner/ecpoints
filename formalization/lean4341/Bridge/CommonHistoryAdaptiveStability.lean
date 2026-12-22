import Bridge.CommonHistoryAdaptiveElementary
import Bridge.PowerLawStability

/-!
# From masked estimates to simultaneous stability and the realized joint law
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7100

namespace ECPoints.Conductor.HaarFinite
open ECPoints.Statement ECPoints.Global.RelativeVariety Selmer Filter
open scoped Classical Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
    {G : Type} [CommGroup G] [Fintype G]
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (d m : ℕ)


open ECPoints.Curve ECPoints.CyclicRank ECPoints.Conductor.Primitive Fields
open ECPoints.Exclusion ECPoints.Curve.Sampling.Moments.Counts.Tilt
open scoped Fin.CommRing

variable [Nontrivial G] (hi : (residual E p).IsIrreducible) (hG : IsPGroup p.val G)

include hG

theorem PreparedEstimates.switches (est : PreparedEstimates E p hp G) :
    MarkedSwitchTests E p hp G := by
  intro k ℓ hℓ d m
  let n := max 1 m
  exact ⟨n,le_max_right _ _,
    (est k ℓ hℓ d n (le_max_left _ _)).elementary E p hp k ℓ d n hG⟩

include hi

theorem PreparedEstimates.stability
    (W : RationalLaw (Degree.bound E p (Nat.card G)))
    (est : PreparedEstimates E p hp G) :
    TheoremSimultaneousStability E p G ∧ RealizedJoint E p G :=
  stability_of_prime_law E p hp hi hG W (est.switches E p hp hG)

theorem PreparedEstimates.tight
    (tight : ∀ k, ∀ ℓ : G →* Sampling.Cyclic p (k+1), Function.Surjective ℓ →
      TightAt ℓ (family E p k hp ℓ))
    (est : PreparedEstimates E p hp G) :
    TheoremSimultaneousStability E p G ∧ RealizedJoint E p G :=
  stability_of_tight_tests E p hp hi hG tight (est.switches E p hp hG)

#print axioms PreparedEstimates.switches
#print axioms PreparedEstimates.stability
#print axioms PreparedEstimates.tight

end ECPoints.Conductor.HaarFinite
