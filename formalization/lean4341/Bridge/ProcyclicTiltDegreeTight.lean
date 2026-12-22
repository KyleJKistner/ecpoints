import Bridge.ProcyclicTiltDegreeRestrict
import Bridge.ProcyclicTiltDegreePivot

/-!
# Residual image dichotomy and tightness from one rational counting law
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
variable [Nontrivial G]
    (sur : Function.Surjective π) (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)

variable {g D : ℕ} (size : Nat.card G ≤ g)
    (base : Replacement.Split.commonDegree E p g ≤ D) (W : RationalLaw D)

include hG sur hi size base W

theorem tight_of_width
    (width : Function.Surjective (residual E p).asGroupHom →
      ∀ (S : PrimeSet) (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet)),
      Application.Closed p d π E S hp hG hb) :
    TightAt π (family E p d hp π) := by
  let law := restrict (le_max_left 2 _) base W
  rcases residual_dichotomy E p hp hi with full|⟨coprime,_⟩
  · exact full_of_field p d π E hp hG sur hi full size
      (field_of_law E p hp hi law) (width full)
  exact tight_coprime E p d hp hi hG π size sur coprime law

theorem tight (cap : Modes.degreeCap E p d (Nat.card G) ≤ D) :
    TightAt π (family E p d hp π) :=
  tight_of_width p d π E hp hG sur hi size base W
    (fun _ S hb => Application.closed p d π E S hp hG hb hi cap W)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.tight_of_width
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.tight
