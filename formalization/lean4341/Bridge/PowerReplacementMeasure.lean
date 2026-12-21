import Bridge.PowerReplacementChance

/-!
# Factoring the weighted row on each effectiveness pattern

The prime weights may vary within each panel. Both inertial
directions and unrestricted labels are uniform independently.
The factor depending on rejected data has no retained variables.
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

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)

theorem directions_exist : Nonempty A.Directions := by
  obtain ⟨a⟩ := A.available
  exact ⟨fun i => (a i).1⟩

def coreWeight : A.Core → ℚ := Resample.product A.Directions A.primeWeight

def joint : A.Raw → ℚ := A.resampled A.coreWeight

theorem first (P : A.PrimeRow → Prop) :
    mass A.coreWeight (fun y => P y.1) = mass A.primeWeight P := by
  have := A.directions_exist
  exact Resample.first A.primeWeight P

theorem joint_first (P : A.Core → Prop) :
    mass A.joint (fun x => P (A.core x)) = mass A.coreWeight P := by
  rw [← Resample.first (L := Labels p d m) A.coreWeight P]
  unfold mass
  exact Fintype.sum_equiv A.separate _ _ fun _ => rfl

theorem total_core : (∑ y, A.coreWeight y) = ∑ q, A.primeWeight q := by
  simpa [mass] using A.first (fun _ => True)

theorem total_joint : (∑ x, A.joint x) = ∑ q, A.primeWeight q := by
  rw [← A.total_core]
  simpa [mass] using A.joint_first (fun _ => True)

theorem prime_nonneg (q : A.PrimeRow) : 0 ≤ A.primeWeight q :=
  Finset.prod_nonneg fun i _ => (A.panel i).nonneg _ (Finset.mem_filter.mp (q i).property).1

theorem joint_nonneg (x : A.Raw) : 0 ≤ A.joint x :=
  Resample.product_nonneg (L := Labels p d m) A.coreWeight
    (Resample.product_nonneg (L := A.Directions) A.primeWeight A.prime_nonneg) (A.separate x)

variable (s : Finset (Fin m))

def outsideWeight (y : A.Rejected s) : ℚ :=
  ∏ i, (A.panel i.val).band.ω (y i).val.1.val

def adjustment (y : A.Rejected s) : ℚ :=
  A.outsideWeight s y * Fintype.card (A.pick s).MarkRow /
    Fintype.card A.Directions / Fintype.card (Labels p d m)

theorem adjustment_nonneg (y : A.Rejected s) : 0 ≤ A.adjustment s y := by
  have h : 0 ≤ A.outsideWeight s y :=
    Finset.prod_nonneg fun i _ =>
      (A.panel i.val).nonneg _ (Finset.mem_filter.mp (y i).val.1.property).1
  unfold adjustment
  positivity

theorem prime_split (x : A.On s) :
    A.primeWeight (A.core x.val).1 =
    (A.pick s).primeWeight ((A.pick s).unpack (A.chosen s x)).1 *
      A.outsideWeight s (A.reject s x) := by
  let w := fun i => (A.panel i).band.ω (x.val i).1.val
  have he : (A.pick s).primeWeight ((A.pick s).unpack (A.chosen s x)).1 =
      ∏ i : ↥s, w i.val :=
    Fintype.prod_equiv (positions s) _ (fun i => w i.val) fun _ => rfl
  rw [he]
  have h := (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s) w).symm
  rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ s)) (Finset.Subtype.fintype s)] at h
  exact h

theorem joint_on (x : A.On s) :
    A.joint x.val =
    (A.pick s).measure D (A.chosen s x) * A.adjustment s (A.reject s x) := by
  have := (A.pick s).available
  have hn : (Fintype.card (A.pick s).MarkRow : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change A.primeWeight (A.core x.val).1 / Fintype.card A.Directions /
    Fintype.card (Labels p d m) = _
  rw [A.prime_split s x,measure,(A.pick s).row_weight,Resample.product,adjustment]
  simp only [div_eq_mul_inv]
  field_simp

def conditioned (x : A.On s) := A.joint x.val

theorem conditioned_nonneg (x : A.On s) : 0 ≤ A.conditioned s x :=
  A.joint_nonneg x.val

theorem conditioned_mass (P : Row (A.pick s).X → Prop) :
    mass (A.conditioned s) (fun x => P (A.chosen s x)) =
    mass ((A.pick s).measure D) P * ∑ y, A.adjustment s y := by
  have split :
      mass (A.conditioned s) (fun x => P (A.chosen s x)) =
      mass (fun z : Row (A.pick s).X × A.Rejected s =>
        (A.pick s).measure D z.1 * A.adjustment s z.2) (fun z => P z.1) := by
    unfold mass
    apply Fintype.sum_equiv (A.disintegrate s)
    intro x
    rw [conditioned,A.joint_on D s x]
    rfl
  rw [split,mass,mass,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : P u <;> simp [h,Finset.mul_sum]

theorem conditioned_total :
    (∑ x, A.conditioned s x) =
    (∑ q, (A.pick s).primeWeight q) * ∑ y, A.adjustment s y := by
  rw [← (A.pick s).total_marked Orientation.north]
  simpa [mass] using A.conditioned_mass Orientation.north s (fun _ => True)

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.total_joint
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.joint_on
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.conditioned_mass
