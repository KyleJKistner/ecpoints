import Bridge.PowerReplacementSilentAtoms

/-!
# A full silent stratum has the original marked measure

The kernel multiplicity counts the unprojected inertia generators.
The row weight includes the entire silent fibre. The model measure
then spreads this weight equally across its assigned labels.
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

variable (hG : IsPGroup p.val G) (c : (J.model y odd).A.Core)
  (z : (J.model y odd).A.Values (J.model y odd).I c)


def unitAt (X : ℝ) : ℚ :=
  (Fintype.card (J.lift y odd).Extra : ℚ) / Nat.card ↥(MarkedSpace G X)

def row (X : ℝ) : ℚ :=
  Fintype.card P.Pair * unitAt (J := J) y odd X

def weight (X : ℝ) : ℚ :=
  Fintype.card (J.model y odd).A.Directions * P.row y odd X

def atomMass (X : ℝ) : ℚ :=
  (Nat.card {φ : ↥(MarkedSpace G X) // P.atom y odd hG c z X φ} : ℚ) /
    Nat.card ↥(MarkedSpace G X)

theorem unitAt_nonneg : 0 ≤ unitAt (J := J) y odd X :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem row_nonneg : 0 ≤ P.row y odd X :=
  mul_nonneg (Nat.cast_nonneg _) (unitAt_nonneg y odd)

theorem weight_nonneg : 0 ≤ P.weight y odd X :=
  mul_nonneg (Nat.cast_nonneg _) (P.row_nonneg y odd)

variable (unif : (J.model y odd).A.Counting)

include unif in
theorem budget_formula :
    P.weight y odd X * (J.model y odd).A.markedWeight (J.model y odd).I ⟨c,z⟩ =
      P.row y odd X / Fintype.card ((J.model y odd).A.Values (J.model y odd).I c) := by
  let A := (J.model y odd).A
  have : Nonempty A.Directions := A.directions_exist
  have hn : (Fintype.card A.Directions : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (Fintype.card A.Directions : ℚ) * P.row y odd X *
    (A.primeWeight c.1 / Fintype.card A.Directions /
      Fintype.card (A.Values (J.model y odd).I c)) = _
  rw [A.one unif, ← mul_div_assoc, mul_comm _ (P.row y odd X), mul_assoc,
    mul_one_div_cancel hn, mul_one]

include unif in
theorem total_formula :
    P.weight y odd X * (J.model y odd).weight =
      Fintype.card (J.model y odd).A.Core * P.row y odd X := by
  unfold RankStratum.weight weight ArrayData.Core
  simp_rw [(J.model y odd).A.one unif]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Nat.cast_mul, mul_comm, mul_assoc]

theorem core_formula :
    (Fintype.card (J.model y odd).A.Core : ℚ) * P.row y odd X =
      (Nat.card (P.Draw y odd) : ℚ) / Nat.card ↥(MarkedSpace G X) := by
  rw [Nat.card_congr (P.encode y odd)]
  unfold row unitAt
  simp only [Nat.card_eq_fintype_card, Nat.cast_mul, Fintype.card_prod, ArrayData.Core]
  ring

namespace Live
variable {P y odd} (h : P.Live y odd X)

include h in
theorem atom_formula :
    P.atomMass y odd hG c z X =
      (P.pivotCount y odd c (target (J := J) y odd c z) : ℚ) *
        unitAt (J := J) y odd X := by
  rw [atomMass,h.count hG c z,Nat.cast_mul, mul_comm, mul_div_assoc]
  rfl

include h in
theorem result_formula :
    P.atomMass y odd hG c z X =
      (Nat.card {u : P.Pair // P.result y odd c u = z} : ℚ) *
        unitAt (J := J) y odd X := by
  rw [h.atom_formula hG c z]
  exact congrArg (fun n : ℕ => (n : ℚ) * unitAt (J := J) y odd X)
    (Nat.card_congr (Equiv.subtypeEquivRight
      (fun u => (P.result_eq_iff y odd c u z).symm)))

include h unif in
theorem measured :
    P.weight y odd X * (J.model y odd).weight =
      (Nat.card {φ : ↥(MarkedSpace G X) // P.keep y odd X φ} : ℚ) /
        Nat.card ↥(MarkedSpace G X) := by
  rw [P.total_formula y odd unif, P.core_formula y odd, Nat.card_congr h.all]

end Live
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.budget_formula
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.result_formula
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.measured
