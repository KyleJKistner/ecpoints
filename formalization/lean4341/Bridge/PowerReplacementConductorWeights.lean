import Bridge.PowerReplacementConductorFibre
import Bridge.PowerAssignedTable

/-!
# Exact masses in an original conductor stratum

All counts are relative to the same full marked sample. In particular
no normalization by the size of a potentially empty row is needed.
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
open ECPoints.Conductor.Primitive ECPoints.Resample
namespace ConductorBands
variable (J : ConductorBands E m ℓ) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
  (hG : IsPGroup p.val G) (X : ℝ)


variable (c : (J.model y odd).A.Core)

def deposit (w : J.Cell y odd hG X c) := unitMass (MarkedSpace G X) w.val

theorem deposit_nonneg (w : J.Cell y odd hG X c) : 0 ≤ J.deposit y odd hG X c w :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

def rowMass : ℚ := (Nat.card (J.Cell y odd hG X c) : ℚ) / Nat.card ↥(MarkedSpace G X)

def atMass (z : (J.model y odd).A.Values (J.model y odd).I c) : ℚ :=
  (Nat.card {φ : ↥(MarkedSpace G X) // J.Observed y odd hG c z φ} : ℚ) / Nat.card ↥(MarkedSpace G X)

variable [Fintype ↥(MarkedSpace G X)]

theorem actual_atom (z : (J.model y odd).A.Values (J.model y odd).I c) :
    atoms (J.deposit y odd hG X c) (J.readCell y odd hG X c) z = J.atMass y odd hG X c z := by
  rw [atMass,← Nat.card_congr (J.atomEquiv y odd hG X c z)]
  unfold atoms mass deposit unitMass
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

theorem actual_row :
    (∑ w, J.deposit y odd hG X c w) = J.rowMass y odd hG X c := by
  unfold deposit unitMass rowMass
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

theorem total_atMass :
    (∑ z, J.atMass y odd hG X c z) = J.rowMass y odd hG X c := by
  simp_rw [← J.actual_atom y odd hG X c]
  rw [total_atoms,J.actual_row]

theorem row_sum :
    (∑ c, J.rowMass y odd hG X c) =
      (Nat.card (J.Kept y odd hG X) : ℚ) / Nat.card ↥(MarkedSpace G X) := by
  rw [← Nat.card_congr (J.partition y odd hG X)]
  simp only [rowMass,Nat.card_eq_fintype_card,Grouped,Fintype.card_sigma,
    Nat.cast_sum,Finset.sum_div]

theorem fits :
    Fits (fun u : J.Grouped y odd hG X => J.deposit y odd hG X u.1 u.2)
      (J.mark y odd hG X) (unitMass (MarkedSpace G X)) :=
  fits_of_injective (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    (J.mark y odd hG X).injective (fun _ => le_rfl)

end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.actual_atom
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.total_atMass
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.row_sum
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.fits
