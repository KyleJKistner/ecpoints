import Bridge.ProcyclicTiltDegreeScreen

/-!
# One explicit arithmetic input for every irreducible image and quotient
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


open ECPoints.Exclusion ECPoints.Drift
open ECPoints.Curve.Record (Cycle UnramClass classes)
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety ECPoints.PowerLocal.Conditioning
open ConductorBands.SilentBand
open Selmer.Support
variable
    (sur : Function.Surjective π) (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)

variable {g : ℕ} (size : Nat.card G ≤ g)

include hG sur hi size

theorem uniform_of_le {D : ℕ} (h : bound E p g ≤ D) (W : RationalLaw D) :
    TightAt π (family E p d hp π) := by
  have : Nontrivial G := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    refine lt_of_lt_of_le ?_ (Nat.card_le_card_of_surjective π sur)
    rw [Sampling.cyclic_card]
    exact one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero _)
  apply tight_of_width p d π E hp hG sur hi size ((le_max_left _ _).trans h) W
  intro _ S hb
  have hcap := (cap p d π E hp sur hi size).trans h
  exact Ideals.sufficient p d π E S hp hG hb hi
    ((Ideals.input_iff p d π E S hp hG hb).mpr
      (screened p d π E S hp hG hb size W hcap))

/-- The law depends on E, p and the group order bound only. -/
theorem uniform (W : RationalLaw (bound E p g)) :
    TightAt π (family E p d hp π) :=
  uniform_of_le p d π E hp hG sur hi size le_rfl W

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.uniform_of_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.uniform
