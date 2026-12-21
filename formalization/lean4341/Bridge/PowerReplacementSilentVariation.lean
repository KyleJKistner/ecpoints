import Bridge.PowerReplacementSilentMass
import Bridge.PowerReplacementSilentMarginal

/-!
# Normalized excess in one projected row

The uniform law on silent prime and generator pairs is conditional on
the projected row. The forgotten kernel coordinates have already been
counted in its exact mass.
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


open Conditioning

variable (L : ℕ)

def variation : ℝ :=
  ∑ z : (J.model y odd).A.Values (J.model y odd).I c,
    max (prob (fun u => P.result y odd c u = z) -
      (L : ℝ) / Fintype.card ((J.model y odd).A.Values (J.model y odd).I c)) 0

theorem variation_le_one : P.variation y odd c L ≤ 1 := by
  unfold variation
  refine (Finset.sum_le_sum (fun z _ => max_le
    (sub_le_self _ (div_nonneg (Nat.cast_nonneg L) (Nat.cast_nonneg _)))
    (prob_nonneg (fun u => P.result y odd c u = z)))).trans ?_
  exact (Marginal.event (P.result y odd c) Finset.univ).trans_le (prob_le_one _)

theorem variation_le [Nonempty P.Pair] {U : Type} [Fintype U] [Nonempty U]
    (π : (J.model y odd).A.Values (J.model y odd).I c → U)
    (size : Fintype.card ((J.model y odd).A.Values (J.model y odd).I c) ≤ L * Fintype.card U) :
    P.variation y odd c L ≤
      (∑ v, |prob (fun u => π (P.result y odd c u) = v) - 1 / (Fintype.card U : ℝ)|) / 2 :=
  Marginal.joint (P.result y odd c) π L size

def excess (X : ℝ) (L : ℕ) : ℚ :=
  ∑ c, ∑ z : (J.model y odd).A.Values (J.model y odd).I c,
    max (P.atomMass y odd hG c z X - (L : ℚ) * P.weight y odd X *
      (J.model y odd).A.markedWeight (J.model y odd).I ⟨c,z⟩) 0

namespace Live
variable {P y odd} (h : P.Live y odd X)

include h in
theorem mass_probability :
    (P.atomMass y odd hG c z X : ℝ) =
      (P.row y odd X : ℝ) * prob (fun u => P.result y odd c u = z) := by
  rw [h.result_formula hG c z, row, prob, Rat.cast_mul, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_natCast]
  cases isEmpty_or_nonempty P.Pair with
  | inl _ => simp [Nat.card_eq_fintype_card]
  | inr _ =>
    have hn : (Fintype.card P.Pair : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Nat.card_eq_fintype_card (α := P.Pair)]
    field_simp

include h in
theorem excess_formula (unif : (J.model y odd).A.Counting) :
    (P.excess y odd hG X L : ℝ) =
      ∑ c, (P.row y odd X : ℝ) * P.variation y odd c L := by
  have hn : (0 : ℝ) ≤ P.row y odd X := by exact_mod_cast (P.row_nonneg y odd (X := X))
  rw [excess, Rat.cast_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Rat.cast_sum, variation, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Rat.cast_max, Rat.cast_sub, Rat.cast_zero, mul_assoc, P.budget_formula y odd c z unif,
    h.mass_probability hG c z, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_natCast,
    mul_max_of_nonneg _ _ hn, mul_zero, mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_comm (L : ℝ)]

end Live

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.variation_le
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.excess_formula
