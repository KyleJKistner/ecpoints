import Bridge.ProcyclicTiltDegreeDelta

/-!
# Uniform counting premises across curves and odd primes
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

open ECPoints.Curve.Record

def ceiling (p : Nat.Primes) (g : ℕ) : ℕ :=
  let δ := p.val * (p.val^2 - 1)
  max (max 2 (g * δ * max g (p.val^2))) ((g - 1) * δ * (g * p.val^4 * g))

theorem curve_bound (g : ℕ) : bound E p g ≤ ceiling p g := by
  have le := delta_le E p
  unfold bound Replacement.Split.commonDegree ceiling
  exact max_le_max (max_le_max le_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))

theorem ceiling_le {g : ℕ} (pg : p.val ≤ g) : ceiling p g ≤ g^10 := by
  have one : 1 ≤ g := p.property.pos.trans_le pg
  have two : 2 ≤ g := p.property.two_le.trans pg
  have a : p.val * (p.val^2 - 1) ≤ g^3 := calc
    _ ≤ g * g^2 := Nat.mul_le_mul pg ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left pg _))
    _ = _ := by ring
  have b : max g (p.val^2) ≤ g^2 := max_le (le_self_pow₀ one (by decide))
    (Nat.pow_le_pow_left pg _)
  refine max_le (max_le (two.trans (le_self_pow₀ one (by decide))) ?_) ?_
  · calc
      _ ≤ g * g^3 * g^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b
      _ = g^6 := by ring
      _ ≤ _ := Nat.pow_le_pow_right one (by decide)
  calc
    _ ≤ g * g^3 * (g * g^4 * g) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) a)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pg _)))
    _ = _ := by ring

variable {g : ℕ} (size : Nat.card G ≤ g)
include hG sur hi size

theorem curve_free (W : RationalLaw (ceiling p g)) :
    TightAt π (family E p d hp π) :=
  uniform_of_le p d π E hp hG sur hi size (curve_bound p E g) W

theorem all_odd (W : RationalLaw (g^10)) :
    TightAt π (family E p d hp π) := by
  have hd : p.val^(d+1) ≤ g := by
    rw [← Sampling.cyclic_card p (d+1)]
    exact (Nat.card_le_card_of_surjective π sur).trans size
  have pg : p.val ≤ g := (le_self_pow₀ p.property.pos (Nat.succ_ne_zero _)).trans hd
  exact uniform_of_le p d π E hp hG sur hi size ((curve_bound p E g).trans (ceiling_le p pg)) W

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.curve_bound
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.ceiling_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.curve_free
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.all_odd
