import Bridge.PowerReplacementSilentCell

/-!
# Variable prime support of a full silent draw

The exact retained product includes the silent prime. Its size is
controlled by the original conductor as soon as all variable primes
were occupied in that reference.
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

def used : PrimeSet :=
  insert (q₀) (Finset.univ.image (v₀))

theorem mem_used (q : Nat.Primes) :
    q ∈ P.used y odd x ↔ q = q₀ ∨ q ∈ Set.range (v₀) := by
  simp only [used,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range]

theorem used_inside : P.used y odd x ⊆ J.T := by
  intro q hq
  rcases (P.mem_used y odd x q).mp hq with rfl|⟨i,rfl⟩
  · exact P.inside_at x.2
  · exact J.place_deleted y odd _ i

theorem pivot_fresh : q₀ ∉ Finset.univ.image (v₀) := by
  intro h
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
  exact P.pivot_out y odd x ⟨i,e⟩

theorem used_card : (P.used y odd x).card = m+1 := by
  rw [used,Finset.card_insert_of_notMem (P.pivot_fresh y odd x),
    Finset.card_image_of_injective _ ((A₀).separate_places _),
    Finset.card_univ,Fintype.card_fin]
  rfl

theorem charge_eq :
    P.charge y odd x = Removed.divisor J.T y * PowerLocal.Split.modulus (P.used y odd x) := by
  rw [used,PowerLocal.Split.modulus,Finset.prod_insert (P.pivot_fresh y odd x),
    Finset.prod_image ((A₀).separate_places _).injOn, mul_comm (q₀).val, ← mul_assoc]
  rfl

theorem charge_dvd (hs : P.used y odd x ⊆ PowerLocal.Split.support y.2) :
    P.charge y odd x ∣ kwConductor (IntermediateField.fixedField (Tame.realize y).val.ker) := by
  have ha : P.used y odd x ⊆ PowerLocal.Split.chosen (PowerLocal.Split.record J.T y.2) := by
    rw [PowerLocal.Split.chosen_record]
    exact Finset.subset_inter hs (P.used_inside y odd x)
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun q : Nat.Primes => q.val) ha
  rw [P.charge_eq,Tame.reduced_conductor J.T y,Removed.divisor,mul_right_comm]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ hd) _

theorem used_bound (T : PrimeSet)
    (hs : P.used y odd x ⊆ PowerLocal.Split.support (Tame.reduced T y)) :
    m+1 ≤ (Tame.reduced T y).1.val.primeFactors.card := by
  rw [← P.used_card y odd x]
  apply (Finset.card_le_card hs).trans
  exact Finset.card_image_le.trans_eq Finset.card_attach

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.charge_dvd
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.used_bound
