import MRField.Cyclic

/-!
# A common cyclic coordinate for each order

Labels for different fields act on exactly the same group of indices.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith.CFT
abbrev Circle (d : ℕ) := rootsOfUnity d qbar

namespace Character
variable {k : Type} [Field k] [NumberField k] {d : ℕ} {χ : Character k}
  (h : orderOf χ = d)

def rotation (h : orderOf χ = d) : GK k →* Circle d :=
  χ.toUnits.codRestrict _ fun g => by
    rw [mem_rootsOfUnity]
    apply Units.ext
    change χ g ^ d = (1 : qbar)
    rw [← Char.pow_apply,← h,pow_orderOf_eq_one]
    rfl

omit [NumberField k] in
@[simp] theorem rotation_val (h : orderOf χ = d) (g : GK k) :
    ((rotation h g).val : qbar) = χ g := rfl

omit [NumberField k] in
theorem rotation_ker (h : orderOf χ = d) : (rotation h).ker = χ.ker := by
  ext g
  exact ⟨fun e => congrArg (fun z : Circle d => (z.val : qbar))
    (show rotation h g = 1 from e), fun e => Subtype.ext (Units.ext e)⟩

omit [NumberField k] in
theorem smaller_ker (h : orderOf χ = d) (p : ℕ) (g : GK k) :
    rotation h g ^ p = 1 ↔ g ∈ (χ^p).ker := by
  rw [Char.mem_ker,Char.pow_apply]
  exact ⟨fun e => congrArg (fun z : Circle d => (z.val : qbar)) e,
    fun e => Subtype.ext (Units.ext e)⟩

omit [NumberField k] in
theorem locally_constant (h : orderOf χ = d) : IsLocallyConstant (rotation h) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp χ.locallyConstant g] with x hx
  exact Subtype.ext (Units.ext hx)

theorem onto (h : orderOf χ = d) : Function.Surjective (rotation h) := by
  have : NeZero d := ⟨h ▸ χ.orderOf_pos.ne'⟩
  apply MonoidHom.range_eq_top.mp
  apply Subgroup.eq_top_of_card_eq
  rw [← Subgroup.index_ker,rotation_ker,← χ.orderOf_eq χ.finiteIndex_ker,h]
  exact (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _).symm

omit [NumberField k] in
theorem step_order {p a : ℕ} (hp : p.Prime) (h : orderOf χ = p^(a+1)) :
    orderOf (χ ^ p) = p ^ a := by
  rw [orderOf_pow_of_dvd hp.ne_zero (h.symm ▸ dvd_pow_self _ (Nat.succ_ne_zero a)),h,
      pow_succ,Nat.mul_div_cancel _ hp.pos]

end Character
end MRField
#print axioms MRField.Character.onto
