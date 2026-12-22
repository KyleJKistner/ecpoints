import Bridge.PowerReplacementCommonTight
import Bridge.PowerReplacementCommonInduction
import Bridge.CommonHistoryIdealSlots

/-!
# One scalar input for tightness and all bounded switch records

The trial hypothesis is the exact readiness predicate of
`PairSchedule.ideal_slots`.  Its endpoint and field tests are simultaneous
in the prior history. No claim of one degree cap for unbounded record
sizes is made.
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

open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety ECPoints.PowerLocal.Conditioning
open ConductorBands.SilentBand
open PairSchedule

def jointBound (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (g h d₀ : ℕ) :=
  max (bound E p g) (fieldCap p h d₀)

variable {D : ℕ} (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (g h d₀ : ℕ) (hp : 3 ≤ p.val) (W : IdealLaw D)

structure Shared : Prop where
  tight : ∀ {G : Type} [CommGroup G] [Fintype G], IsPGroup p.val G → Nat.card G ≤ g →
    ∀ (d : ℕ) (π : G →* Sampling.Cyclic p (d+1)), Function.Surjective π →
      TightAt π (family E p d hp π)
  cap : fieldCap p h d₀ ≤ D
  ready : ∀ (S : Finset Nat.Primes) (C : ℝ), ∀ᶠ X : ℝ in atTop,
    Packet.IdealReady W S ((fieldCap_ge p h d₀).trans cap) h d₀ C E p X

theorem shared (hi : (residual E p).IsIrreducible)
    (enough : jointBound E p g h d₀ ≤ D) : Shared E p g h d₀ hp W where
  tight hG size d π sur :=
    uniform_ideal_of_le p d π E hp hG sur hi size ((le_max_left _ _).trans enough) W
  cap := (le_max_right _ _).trans enough
  ready S C := Packet.ideal_ready W S _ h d₀ C E p

theorem shared_scalar (hi : (residual E p).IsIrreducible)
    (U : PrimeIdeals.Scalar.Input (jointBound E p g h d₀)) :
    Shared E p g h d₀ hp U.law :=
  shared E p g h d₀ hp U.law hi le_rfl

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.shared
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.shared_scalar
