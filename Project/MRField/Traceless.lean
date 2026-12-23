import MRField.Rotation

/-!
# The integral trace kernel on a finite abelian group
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

instance circleFintype {d : ℕ} [NeZero d] : Fintype (Circle d) := Fintype.ofFinite _

abbrev Last (p : ℕ) (C : Type) [CommGroup C] : Subgroup C :=
  (powMonoidHom (α := C) p).ker

def InfiniteOrder {M : Type} [AddCommGroup M] (x : M) : Prop :=
  ∀ n : ℕ, 0 < n → n • x ≠ 0

namespace Orbit
variable {C M : Type} [CommGroup C] [Fintype C] [AddCommGroup M]

def trace (H : Subgroup C) (F : C → M) (i : C) := ∑ h : H, F (h.val * i)

def integral (H : Subgroup C) (M : Type) [AddCommGroup M] : AddSubgroup (C → M) where
  carrier := {F | ∀ i, trace H F i = 0}
  zero_mem' := by intro i; simp [trace]
  add_mem' := by
    intro F G h g i
    change ∀ i, trace H F i = 0 at h
    change ∀ i, trace H G i = 0 at g
    simp only [trace,Pi.add_apply,Finset.sum_add_distrib]
    exact (congrArg₂ (·+·) (h i) (g i)).trans (add_zero _)
  neg_mem' := by
    intro F h i
    simp only [trace,Pi.neg_apply,Finset.sum_neg_distrib]
    exact (congrArg Neg.neg (h i)).trans neg_zero

theorem mem {H : Subgroup C} {F : C → M} :
    F ∈ integral H M ↔ ∀ i, trace H F i = 0 := Iff.rfl

theorem same (H : Subgroup C) (F : C → M) (h : H) (i : C) :
    trace H F (h.val * i) = trace H F i := by
  simpa only [trace,Equiv.coe_mulRight,Subgroup.coe_mul,mul_assoc] using
    Equiv.sum_comp (Equiv.mulRight h) (fun t : H => F (t.val * i))

theorem difference (H : Subgroup C) (F : C → M) (h : H) :
    (fun i => F (h.val * i) - F i) ∈ integral H M := by
  intro i
  simp only [trace,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  simpa only [Equiv.coe_mulLeft,Subgroup.coe_mul,mul_assoc] using
    Equiv.sum_comp (Equiv.mulLeft h) (fun t : H => F (t.val * i))

theorem reflection (H : Subgroup C) (F : C → M) (hF : F ∈ integral H M) :
    (fun i => F i⁻¹) ∈ integral H M := by
  intro i
  have he := Equiv.sum_comp (Equiv.inv H) (fun t : H => F (t.val * i⁻¹))
  simp only [trace,mul_inv_rev]
  rw [show (fun t : H => F (i⁻¹ * t.val⁻¹)) =
    (fun t : H => F ((Equiv.inv H t).val * i⁻¹)) from
      funext fun t => congrArg F (mul_comm _ _)]
  exact he.trans (hF _)

end Orbit
end MRField
#print axioms MRField.Orbit.difference
