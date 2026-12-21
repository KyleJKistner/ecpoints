import Bridge.PowerReplacementRemoved

/-!
# The unsampled screen divides the actual conductor

The deleted conductor factors include every selected prime once.
Multiplying the product of those primes by the retained conductor
divisor therefore gives a divisor of the original conductor. The
argument also allows deleting other positions such as a silent pivot.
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
namespace Removed
variable {G : Type} [CommGroup G] [Fintype G] {a : ℕ} {X : ℝ}
  (ℓ : G →* Sampling.Cyclic p (d+1)) (T : PrimeSet) (y : Tame.Coordinates p a G X)

theorem factors (v : Fin m → Nat.Primes) (inj : Function.Injective v)
    (inside : ∀ i, v i ∈ T) (present : ∀ i, v i ∈ PowerLocal.Split.support y.2) :
    (∏ i, (v i).val) ∣ PowerLocal.Split.modulus
      (PowerLocal.Split.chosen (PowerLocal.Split.record T y.2)) := by
  rw [PowerLocal.Split.chosen_record,PowerLocal.Split.modulus]
  have sub : Finset.univ.image v ⊆ PowerLocal.Split.support y.2 ∩ T := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_inter.mpr ⟨present i,inside i⟩
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun q : Nat.Primes => q.val) sub
  rwa [Finset.prod_image inj.injOn] at h

theorem conductor (v : Fin m → Nat.Primes) (inj : Function.Injective v)
    (inside : ∀ i, v i ∈ T) (present : ∀ i, v i ∈ PowerLocal.Split.support y.2) :
    divisor T y * ∏ i, (v i).val ∣
      kwConductor (IntermediateField.fixedField (Tame.realize y).val.ker) := by
  rw [Tame.reduced_conductor T y,divisor,mul_right_comm]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ (factors T y v inj inside present)) _

end Removed

namespace ArrayData.MarkLift
variable {G : Type} [CommGroup G] {A : ArrayData E p d m} {ℓ : G →* Sampling.Cyclic p (d+1)}
  (R : A.MarkLift ℓ)
variable [Fintype G] {a : ℕ} {X : ℝ} {y : Tame.Coordinates p a G X}
  {v : Fin m → Nat.Primes} (T : PrimeSet) (inside : ∀ i, v i ∈ T)

namespace Located
variable {R} (h : R.Located y v)

include h in
theorem injective : Function.Injective v :=
  A.separate_places (R.down ∅ (h.observe ∅)).1

include inside in
theorem completed :
    A.completed (Removed.divisor T y) h.row ∣
      kwConductor (IntermediateField.fixedField (Tame.realize y).val.ker) :=
  Removed.conductor T y v h.injective inside h.support

end Located

namespace Found
variable {R} {φ : ↥(MarkedSpace G X)} (h : R.Found φ v) (odd : 3 ≤ p.val) (hG : IsPGroup p.val G)

include inside in
theorem completed :
    A.completed (Removed.divisor T (Tame.markedCoordinates p odd hG φ))
      (h.located odd hG).row ∣ kwConductor (fixedField φ.val) := by
  have e := (h.located odd hG).completed T inside
  rw [Tame.realize_marked] at e
  exact e

include inside h in
theorem completed_row (q : A.PrimeRow) (hq : ∀ i, (q i).val = v i) :
    A.completed (Removed.divisor T (Tame.markedCoordinates p odd hG φ)) q ∣
      kwConductor (fixedField φ.val) := by
  have eq : q = (h.located odd hG).row := funext fun i => Subtype.ext (hq i)
  rw [eq]
  exact h.completed T inside odd hG

end Found
end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Removed.conductor
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Located.completed
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Found.completed
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.Found.completed_row
