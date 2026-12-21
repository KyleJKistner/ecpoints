import Selmer.FrameTuples

/-!
# The integral image of the cyclic difference

There is no restriction on torsion in the coefficient group. In
particular no division by p occurs on the augmentation subgroup.
-/

noncomputable section
set_option autoImplicit false

namespace ECPoints.Global.CyclotomicVariety
open Selmer.SwitchRing.Frame.Arithmetic
open scoped Fin.NatCast Fin.CommRing

variable {n : ℕ} [NeZero n] {P : Type*} [AddCommGroup P]

lemma difference (x : Fin n → P) (sum : ∑ i, x i = 0) :
    ∃ y : Fin n → P, ∀ i, y (i+1) - y i = x i := by
  let s (a : ℕ) := ∑ k ∈ Finset.range a, x (k : Fin n)
  have h (a : ℕ) (ha : a ≤ n) : s ((a : Fin n).val) = s a := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [Fin.natCast_self,Fin.val_zero]
      unfold s
      rw [Finset.range_zero,Finset.sum_empty,Finset.sum_range,← sum]
      exact Finset.sum_congr rfl fun i _ => congrArg x (Fin.cast_val_eq_self i).symm
    · rw [Fin.val_natCast,Nat.mod_eq_of_lt ha]
  refine ⟨fun i => s i.val,fun i => ?_⟩
  have e : i + 1 = ((i.val+1 : ℕ) : Fin n) := by rw [Nat.cast_add,Nat.cast_one,
    Fin.cast_val_eq_self]
  change s (i+1).val - s i.val = x i
  rw [e,h (i.val+1) i.isLt]
  change (∑ k ∈ Finset.range (i.val+1), x (k : Fin n)) - s i.val = x i
  rw [Finset.sum_range_succ,Fin.cast_val_eq_self]
  exact add_sub_cancel_left _ _

section Model
variable {B : Type*} [AddCommGroup B]

def ontoTuples (j : B →+ (Fin n → P)) (hi : Function.Injective j)
    (hz : ∀ b, ∑ a, j b a = 0)
    (hs : ∀ x : Fin n → P, ∃ b, ∀ a, j b a = x (a+1) - x a) :
    B ≃+ Tuples n P :=
  AddEquiv.ofBijective (j.codRestrict (normZero n P) hz) (by
    constructor
    · intro x y h
      exact hi (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx⟩ := difference y.val y.property
      obtain ⟨b,hb⟩ := hs x
      exact ⟨b,Subtype.ext (funext fun a => (hb a).trans (hx a))⟩)

end Model
end ECPoints.Global.CyclotomicVariety

#print axioms ECPoints.Global.CyclotomicVariety.difference
#print axioms ECPoints.Global.CyclotomicVariety.ontoTuples
