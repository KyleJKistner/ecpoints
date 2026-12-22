import Bridge.PowerBadConductor

/-!
# One bounded-degree exceptional family for one original draw
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application
open Filter Finset
open scoped Topology Classical



open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning ECPoints.Statement
open ECPoints.Exclusion Selmer.Support

variable {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
  (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good)
  (T : ℝ → ℕ)

include hp hG in
theorem diagonal (ht : Tendsto T atTop atTop) :
    rare (fun X (φ : ↥(MarkedSpace G X)) =>
      Exclusion.hit F (T X) (kwConductor (fixedField φ.val))) :=
  Exclusion.rare_marked F p hp hG T ht

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.diagonal
