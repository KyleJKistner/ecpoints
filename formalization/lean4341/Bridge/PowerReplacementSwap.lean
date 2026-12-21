import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

/-!
# A one-coordinate test in a weighted finite sample

An involution replaces the tested coordinate by an independent mark.
Only balance on the old cell is needed. This form allows cells with
zero mass and unnormalized input weights.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace ECPoints.PowerLocal.Replacement

structure Swap (Ω X : Type) where
  key : Ω → X
  reset : Ω → X → Ω
  get : ∀ y z, key (reset y z) = z
  undo : ∀ y z, reset (reset y z) (key y) = y

namespace Swap
variable {Ω X : Type} [Fintype X] (R : Swap Ω X)
  (s : Finset Ω) (μ : Ω → ℚ) (w : X → ℚ)

def change (x : Ω × X) : Ω × X := (R.reset x.1 x.2,R.key x.1)

omit [Fintype X] in
theorem inverse (x : Ω × X) : R.change (R.change x) = x := by
  simp only [change,R.undo,R.get]

theorem identity (stable : ∀ y ∈ s, ∀ z, R.reset y z ∈ s)
    (balance : ∀ y ∈ s, ∀ z, μ y * w z = μ (R.reset y z) * w (R.key y)) (P : X → Prop) :
    (∑ y ∈ s, if P (R.key y) then μ y else 0) * (∑ z, w z) =
      (∑ y ∈ s, μ y) * (∑ z, if P z then w z else 0) := by
  let U := s ×ˢ (Finset.univ : Finset X)
  have mem : ∀ x ∈ U, R.change x ∈ U :=
    fun x hx => Finset.mem_product.mpr ⟨stable _ (Finset.mem_product.mp hx).1 _,Finset.mem_univ _⟩
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,← Finset.sum_product',← Finset.sum_product']
  refine Finset.sum_nbij' R.change R.change mem mem (fun x _ => R.inverse x)
    (fun x _ => R.inverse x) ?_
  rintro ⟨y,z⟩ hy
  by_cases h : P (R.key y)
  · simpa only [change,h,ite_true] using balance y (Finset.mem_product.mp hy).1 z
  · simp only [change,h,ite_false,zero_mul,mul_zero]

theorem bound (pos : ∀ y, 0 ≤ μ y) (mass : 0 < ∑ z, w z)
    (stable : ∀ y ∈ s, ∀ z, R.reset y z ∈ s)
    (balance : ∀ y ∈ s, ∀ z, μ y * w z = μ (R.reset y z) * w (R.key y))
    (P : X → Prop) (a : ℚ) (input : (∑ z, if P z then w z else 0) ≤ a * ∑ z, w z) :
    (∑ y ∈ s, if P (R.key y) then μ y else 0) ≤ a * ∑ y ∈ s, μ y := by
  apply le_of_mul_le_mul_right _ mass
  rw [R.identity s μ w stable balance P,mul_assoc a,mul_left_comm a]
  exact mul_le_mul_of_nonneg_left input (Finset.sum_nonneg fun x _ => pos x)

end Swap

namespace Positions
variable {m : ℕ} (X : Fin m → Type)

abbrev Row := ∀ i, X i

def exchange (i : Fin m) : Swap (Row X) (X i) where
  key y := y i
  reset y z := Function.update y i z
  get _ _ := Function.update_self ..
  undo _ _ := by simp only [Function.update_idem,Function.update_eq_self]

variable {X} (w : ∀ i, X i → ℚ)

def weight (y : Row X) := ∏ i, w i (y i)

theorem balance (y : Row X) (i : Fin m) (z : X i) :
    weight w y * w i z = weight w ((exchange X i).reset y z) * w i ((exchange X i).key y) := by
  change weight w y * w i z = weight w (Function.update y i z) * w i (y i)
  let s := Finset.univ.erase i
  have he : (∏ j ∈ s, w j ((Function.update y i z) j)) = ∏ j ∈ s, w j (y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => w j ((Function.update y i z) j)) (Finset.mem_univ i),
    Function.update_self,he]
  ring

end Positions
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Swap.bound
#print axioms ECPoints.PowerLocal.Replacement.Positions.balance
