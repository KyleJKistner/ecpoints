import Bridge.PowerReplacementSilentUsed
import Bridge.PowerLocalBoxIntervalsBudget

/-!
# The marked endpoint budget survives every replacement

The full reference conductor is bounded after inflating once per
prime of the reduced support. A draw consumes at most one factor
per replaced prime, including its silent position.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand
variable (P : J.SilentBand) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
variable {X : ℝ}

variable (x : P.Draw y odd)
local notation "A₀" => RankStratum.A (J.model y odd)
local notation "v₀" => ArrayData.place (A₀) (P.core y odd x)
local notation "q₀" => Subtype.val (Prod.fst (Prod.snd x))

def enlargement (X : ℝ) := 1 + (Real.log X)⁻¹ ^ 2

theorem enlargement_ge (X : ℝ) : 1 ≤ enlargement X :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem interval_ratio {X : ℝ} {i : ℕ} {q r : Nat.Primes}
    (hq : Box.interval X i q) (hr : Box.interval X i r) :
    (q.val : ℝ) ≤ r.val * enlargement X := by
  rw [mul_comm]
  exact hq.2.trans ((geomEnd_succ _ _ _).le.trans
    (mul_le_mul_of_nonneg_left hr.1.le (zero_le_one.trans (enlargement_ge X))))

theorem charge_le (T : PrimeSet)
    (hs : P.used y odd x ⊆ PowerLocal.Split.support (Tame.reduced T y)) :
    P.charge y odd x ≤ kwConductor (IntermediateField.fixedField (Tame.realize y).val.ker) := by
  have h : P.used y odd x ⊆ PowerLocal.Split.support y.2 := by
    erw [PowerLocal.Split.support_keep T y.2] at hs
    exact hs.trans Finset.sdiff_subset
  have hp : 0 < kwConductor (IntermediateField.fixedField (Tame.realize y).val.ker) := by
    rw [Tame.realize,Tame.exact_conductor]
    exact Nat.mul_pos (Tame.cost_pos _) (Tame.sample_pos _)
  exact Nat.le_of_dvd hp (P.charge_dvd y odd x h)


theorem inflate (T : PrimeSet)
    (budget : ((Tame.reduced T y).1.val : ℝ) *
        (enlargement Y) ^ (Tame.reduced T y).1.val.primeFactors.card ≤ Tame.adjusted T y) :
    (kwConductor (IntermediateField.fixedField (Tame.realize y).val.ker) : ℝ) *
        (enlargement Y) ^ (Tame.reduced T y).1.val.primeFactors.card ≤ Y := by
  unfold Tame.adjusted at budget
  rw [le_div_iff₀ (PowerLocal.Split.cost_pos _),le_div_iff₀ (Tame.cost_real_pos _)] at budget
  refine le_trans (le_of_eq ?_) budget
  rw [Tame.reduced_conductor T y, Nat.cast_mul, Nat.cast_mul]
  let a := (Tame.cost y.1 : ℝ)
  let b := PowerLocal.Split.cost (PowerLocal.Split.record T y.2)
  let c := ((Tame.reduced T y).1.val : ℝ)
  let r := enlargement Y ^ (Tame.reduced T y).1.val.primeFactors.card
  change a * b * c * r = c * r * b * a
  ring

theorem charge_scaled (z : P.Draw y odd)
    (wide : ∀ i : Fin m, ((z.1.1 i).val.val : ℝ) ≤ (x.1.1 i).val.val * enlargement Y)
    (silent : (z.2.1.val.val : ℝ) ≤ (q₀).val * enlargement Y) :
    (P.charge y odd z : ℝ) ≤ (P.charge y odd x : ℝ) * enlargement Y ^ (m+1) := by
  let b := Removed.divisor J.T y
  change ((b * ∏ i : Fin m, (z.1.1 i).val.val) * z.2.1.val.val : ℕ) ≤
    (↑((b * ∏ i : Fin m, (x.1.1 i).val.val) * (q₀).val) : ℝ) * enlargement Y ^ (m+1)
  simp only [Nat.cast_mul, Nat.cast_prod]
  have hp : ∏ i : Fin m, ((z.1.1 i).val.val : ℝ) ≤
      ∏ i : Fin m, ((x.1.1 i).val.val : ℝ) * enlargement Y :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => wide i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) silent
    (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      ((Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)).trans hp))).trans_eq ?_
  ring

theorem fits (T : PrimeSet)
    (hs : P.used y odd x ⊆ PowerLocal.Split.support (Tame.reduced T y))
    (budget : ((Tame.reduced T y).1.val : ℝ) *
        (enlargement Y) ^ (Tame.reduced T y).1.val.primeFactors.card ≤ Tame.adjusted T y)
    (z : P.Draw y odd)
    (wide : ∀ i : Fin m, ((z.1.1 i).val.val : ℝ) ≤ (x.1.1 i).val.val * enlargement Y)
    (silent : (z.2.1.val.val : ℝ) ≤ (q₀).val * enlargement Y) :
    (P.charge y odd z : ℝ) ≤ Y :=
  (P.charge_scaled y odd x z wide silent).trans
    ((mul_le_mul (Nat.cast_le.mpr (P.charge_le y odd x T hs))
      (pow_le_pow_right₀ (enlargement_ge Y) (P.used_bound y odd x T hs))
      (pow_nonneg (zero_le_one.trans (enlargement_ge Y)) _) (Nat.cast_nonneg _)).trans
        (inflate y T budget))

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.fits
