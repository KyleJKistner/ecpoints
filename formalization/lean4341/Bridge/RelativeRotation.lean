import Bridge.RelativeSelmer
import Bridge.ProcyclicLinearClasses

/-!
# Translation on the relative primary Selmer group

Every shift on coordinates descends to the global cohomology and
preserves the local Kummer conditions. The sum over the relative
subgroup is zero, before and after passing to cohomology.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200

namespace ECPoints.RelativeTwist
open Function

variable {D : Type} [AddCommGroup D] (B : AddSubgroup D) [Fintype B]
open Selmer KummerPreimage Primitive Bar FibreSubgroup AllPlaces
open Filter Topology
open ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North Gal Reef

variable (E : WeierstrassCurve ℚ) (p : Nat.Primes) (χ : Additive GQ →+ D)
local notation "U₁" => action B (Tate.act E) χ
local notation "X" => Tuples B (Tate.Geom E)

local notation "T" => torsion B E p
local notation "L" => rep B E p χ
local notation "S" => sel B E p χ

open ECPoints.Global.NorthBridge

def shift (d : D) : AddMonoid.End (T) :=
  ((translate B d).comp (T).subtype).codRestrict _ (fun x => by
    obtain ⟨n,h⟩ := x.property
    refine ⟨n,?_⟩
    exact (map_nsmul (translate B d) (p.val ^ n) x.val).symm.trans
      ((congrArg (translate B d) h).trans (map_zero _)))

theorem shift_neg (d : D) (x : T) : shift B E p (-d) (shift B E p d x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change x.val.val (i + -d + d) = x.val.val i
  rw [add_assoc,neg_add_cancel,add_zero]

def shiftEquiv (d : D) : (T) ≃ₗ[ℤ] (T) :=
  (show (T) ≃+ (T) from
    { toFun := shift B E p d
      invFun := shift B E p (-d)
      left_inv := shift_neg B E p d
      right_inv := fun x => by simpa only [neg_neg] using shift_neg B E p (-d) x
      map_add' := map_add _ }).toIntLinearEquiv

theorem shift_commute (d : D) (g : GQ) (x : T) :
    shiftEquiv B E p d ((L) g x) = (L) g (shiftEquiv B E p d x) :=
  Subtype.ext (commute B (Tate.act E) χ d g x.val).symm

abbrev rotateZ (d : D) :=
  LinearClasses.cocycles (shiftEquiv B E p d) (shift_commute B E p χ d) (𝓝)

abbrev rotateH (d : D) :=
  LinearClasses.classes (shiftEquiv B E p d) (shift_commute B E p χ d) (𝓝)

theorem rotateZ_apply (d : D) (z : cycles (L) (𝓝)) (g : GQ) :
    ((rotateZ B E p χ d z).val g).val = translate B d (z.val g).val := rfl

theorem rotateH_mk (d : D) (z : cycles (L) (𝓝)) :
    rotateH B E p χ d ((boundaries (L) (𝓝)).mkQ z) =
      (boundaries (L) (𝓝)).mkQ (rotateZ B E p χ d z) := rfl

theorem rotate_mem (d : D) (x : H1 (L) (𝓝)) (hx : x ∈ (S)) :
    rotateH B E p χ d x ∈ (S) := by
  obtain ⟨z,rfl⟩ := (boundaries (L) (𝓝)).mkQ_surjective x
  rw [rotateH_mk,mem_sel]
  intro q
  obtain ⟨y,hy⟩ := (mem_sel B E p χ z).mp hx q
  refine ⟨translate B d y,funext fun g => ?_⟩
  change RelativeTwist.localAction B E χ q g (translate B d y) - translate B d y =
    atPlace B E q ((rotateZ B E p χ d z).val (loc q g)).val
  rw [rotateZ_apply,RelativeTwist.localAction,commute,← map_sub]
  exact congrArg (translate B d) (congrFun hy g)

def rotation (d : D) : AddMonoid.End (S) :=
  ((rotateH B E p χ d).toLinearMap.toAddMonoidHom.comp (S).subtype).codRestrict _
    (fun x => rotate_mem B E p χ d x.val x.property)

theorem rotation_val (d : D) (x : S) :
    (rotation B E p χ d x).val = rotateH B E p χ d x.val := rfl


theorem rotation_zero (x : S) : rotation B E p χ 0 x = x := by
  apply Subtype.ext
  rw [rotation_val]
  obtain ⟨z,hz⟩ := (boundaries (L) (𝓝)).mkQ_surjective x.val
  rw [← hz,rotateH_mk]
  apply congrArg
  apply Subtype.ext
  funext g
  apply Subtype.ext
  rw [rotateZ_apply]
  exact Subtype.ext (funext fun i => by rw [translate_apply,add_zero])

theorem rotation_add (a b : D) (x : S) :
    rotation B E p χ (a+b) x = rotation B E p χ a (rotation B E p χ b x) := by
  apply Subtype.ext
  rw [rotation_val,rotation_val,rotation_val]
  obtain ⟨z,hz⟩ := (boundaries (L) (𝓝)).mkQ_surjective x.val
  rw [← hz,rotateH_mk,rotateH_mk,rotateH_mk]
  apply congrArg
  apply Subtype.ext
  funext g
  apply Subtype.ext
  rw [rotateZ_apply,rotateZ_apply,rotateZ_apply]
  apply Subtype.ext
  funext i
  rw [translate_apply,translate_apply,translate_apply,add_assoc]

theorem rotation_sum (x : S) : ∑ b : B, rotation B E p χ b.val x = 0 := by
  apply Subtype.ext
  change (S).subtype (∑ b : B, rotation B E p χ b.val x) = 0
  rw [map_sum]
  change ∑ b : B, rotateH B E p χ b.val x.val = 0
  obtain ⟨z,hz⟩ := (boundaries (L) (𝓝)).mkQ_surjective x.val
  have h : ∑ b : B, rotateZ B E p χ b.val z = 0 := by
    apply Subtype.ext
    change (cycles (L) (𝓝)).subtype (∑ b : B, rotateZ B E p χ b.val z) = 0
    rw [map_sum]
    funext g
    rw [Finset.sum_apply]
    apply Subtype.ext
    change (T).subtype (∑ b : B, (rotateZ B E p χ b.val z).val g) = 0
    rw [map_sum]
    exact translate_sum B (z.val g).val
  simp only [← hz,rotateH_mk,← map_sum,h,map_zero]

end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.rotation
#print axioms ECPoints.RelativeTwist.rotation_add
#print axioms ECPoints.RelativeTwist.rotation_sum
