import Selmer.RootLifting
import Selmer.HilbertScalar

/-!
# A finite quotient carrying the residual Kummer cocycle
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre FibreSubgroup Bar
variable {Γ k : Type*} [Group Γ] [Field k] {χ : Γ →* k} {N : Γ → Filter Γ}
  (x : cycles (scalar χ) N)

theorem crossed (g h : Γ) : x.val (g*h) = x.val g + χ g * x.val h := by
  have eq : χ g * x.val h - x.val (g*h) + x.val g = 0 :=
    congrFun (congrFun x.property.2 g) h
  rw [← add_sub_right_comm] at eq
  exact (sub_eq_zero.mp eq).symm.trans (add_comm _ _)

def affineMap (g : Γ) (z : k) := x.val g + χ g * z

theorem affine_one (z : k) : affineMap x 1 z = z := by
  have e := crossed x 1 1
  rw [one_mul,map_one,one_mul] at e
  have h := add_right_cancel ((zero_add (x.val 1)).trans e)
  rw [affineMap,← h,zero_add,map_one,one_mul]

theorem affine_mul (g h : Γ) (z : k) :
    affineMap x (g*h) z = affineMap x g (affineMap x h z) := by
  simp only [affineMap,crossed,map_mul,mul_add,mul_assoc,add_assoc]

def affine : Γ →* Equiv.Perm k where
  toFun g := {
    toFun := affineMap x g
    invFun := affineMap x g⁻¹
    left_inv := fun z => by rw [← affine_mul,inv_mul_cancel,affine_one]
    right_inv := fun z => by rw [← affine_mul,mul_inv_cancel,affine_one] }
  map_one' := Equiv.ext (affine_one x)
  map_mul' g h := Equiv.ext (affine_mul x g h)

theorem affine_zero (g h : Γ) (eq : g⁻¹ * h ∈ (affine x).ker) : x.val g = x.val h := by
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at eq
  have aux : affineMap x g 0 = affineMap x h 0 := congrArg (fun a : Equiv.Perm k => a 0) eq
  simpa only [affineMap,mul_zero,add_zero] using aux

theorem affine_open (lc : LC₁ N χ) : ((affine x).ker : Set Γ) ∈ N 1 := by
  apply Filter.mem_of_superset ((x.property.1 1).and (lc 1))
  intro g h
  change x.val g = x.val 1 ∧ χ g = χ 1 at h
  apply Equiv.ext
  intro z
  change affineMap x g z = z
  rw [affineMap,h.1,h.2]
  exact affine_one x z

theorem affine_finite [Finite k] : Finite (Γ ⧸ (affine x).ker) :=
  Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (affine x)).symm.toEquiv

end Selmer.ArithInv

#print axioms Selmer.ArithInv.affine_finite
#print axioms Selmer.ArithInv.affine_open
