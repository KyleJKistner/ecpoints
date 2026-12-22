import Bridge.ProcyclicTiltDegreeTight

/-!
# A polynomial degree bound independent of the cyclic quotient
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

open ECPoints.Curve.Record Module

/-- Gross degree ceiling for all marked groups of order at most g.
Only the determinant-one residual subgroup appears in this expression. -/
def bound (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (g : ℕ) : ℕ :=
  max (Replacement.Split.commonDegree E p g)
    ((g - 1) * Nat.card (Delta E p) * (g * p.val^4 * g))

include hp hi in
theorem total_lower (b : ℕ) :
    (∑ j ∈ Finset.range b, finrank ℚ (Kummer.linearField E p j)) =
      (p.val^b - 1) * Nat.card (Delta E p) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h : finrank ℚ (Kummer.linearField E p b) =
        Nat.totient (p.val^(b+1)) * Nat.card (Delta E p) :=
      Replacement.Split.lower_degree E p b hp hi
    have e : (p.val ^ b - 1) + p.val ^ b * (p.val - 1) = p.val ^ (b+1) - 1 := by
      have hs := congrArg (p.val ^ b * ·) (Nat.sub_add_cancel (show 1 ≤ p.val from p.property.pos))
      have pos := pow_pos p.property.pos b
      rw [mul_add,mul_one] at hs
      rw [pow_succ]
      omega
    rw [Finset.sum_range_succ,ih,h,Nat.totient_prime_pow_succ p.property,
      ← add_mul,e]

include sur hp hi in
theorem cap {g : ℕ} (size : Nat.card G ≤ g) :
    Modes.degreeCap E p d (Nat.log p.val g) ≤ bound E p g := by
  have hd : p.val^(d+1) ≤ g := by
    rw [← Sampling.cyclic_card p (d+1)]
    exact (Nat.card_le_card_of_surjective π sur).trans size
  have pos : g ≠ 0 := (lt_of_lt_of_le (pow_pos p.property.pos (d+1)) hd).ne'
  rw [Modes.degreeCap,total_lower p E hp hi,bound,pow_add,pow_add]
  refine max_le ((le_max_left 2 _).trans (le_max_left _ _)) ?_
  refine le_trans (Nat.mul_le_mul ?_ ?_) (le_max_right _ _)
  · exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.pow_log_le_self _ pos) 1)
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hd) hd

theorem order_lt {g n : ℕ} {C : Subgroup G} (order : Nat.card C = p.val^(n+1))
    (size : Nat.card G ≤ g) : n < Nat.log p.val g := by
  have h := (Nat.card_le_card_of_injective _ C.subtype_injective).trans size
  rw [order] at h
  exact Nat.le_log_of_pow_le p.property.one_lt h

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.total_lower
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.cap
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.order_lt
