import Selmer.Duality
import Mathlib.Data.ZMod.Defs

/-!
# Why lifting closed representatives would give a false proof

A skew matrix over ℤ/9 has a specialized kernel vector over ℤ/3
which is not the image of any integral kernel vector.
-/
set_option autoImplicit false
namespace Selmer.NonflatExample
open Matrix

abbrev B := ZMod 9
abbrev k := ZMod 3
local instance : StarRing B := starRingOfComm

def reduce : B →+* k where
  toFun x := ((x : Fin 9).val : Fin 3)
  map_one' := by rfl
  map_zero' := by rfl
  map_add' := by decide
  map_mul' := by decide

def skew : Matrix Bool Bool B :=
  Matrix.of fun i j => if i then (if j then 0 else -3) else (if j then 3 else 0)

def v : Bool → k := fun i => if i then 0 else 1

theorem obstruction :
    skewᴴ = -skew ∧ skew.map reduce = 0 ∧
    (skew.map reduce) *ᵥ v = 0 ∧
    ¬ ∃ x : Bool → B, skew *ᵥ x = 0 ∧ reduce ∘ x = v := by
  have hz : skew.map reduce = 0 := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> decide
  refine ⟨?_,hz,by rw [hz,Matrix.zero_mulVec],?_⟩
  · apply Matrix.ext
    intro i j
    cases i <;> cases j <;> rfl
  · rintro ⟨x,hx,he⟩
    have h : reduce (x false) = 1 := congrFun he false
    have force : ∀ r : B, reduce r = 1 → (-3 : B) * r ≠ 0 := by decide
    apply force _ h
    have t := congrFun hx true
    simpa [Matrix.mulVec,dotProduct,skew] using t

end Selmer.NonflatExample
#print axioms Selmer.NonflatExample.obstruction
