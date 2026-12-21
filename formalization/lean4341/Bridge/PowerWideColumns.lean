import Bridge.PowerWide
import Bridge.Survival

/-!
# A one-class test for a width-two exposure

Use the same basis of the old Selmer space for all possible new primes.
The coordinates on the local unramified planes may vary independently.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
namespace ECPoints.PowerLocal
open Module Selmer.WidthTwo
open scoped Classical

section Linear
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {h : ℕ} (S : Submodule k V) (B : Basis (Fin h) k S)
  (L : V →ₗ[k] W) (U : Submodule k W)

theorem read_columns (hu : finrank k U = 2) (le : S.map L ≤ U) :
    ∃ A : Fin h → k × k, rk A = finrank k (S.map L) ∧
      ∀ x : Fin h → k, Fintype.linearCombination k A x = 0 ↔
        L (Fintype.linearCombination k B x).val = 0 := by
  let e := LinearEquiv.ofFinrankEq (R := k) (M := U) (M' := k × k)
    (hu.trans (plane_dim k).symm)
  let R := L.domRestrict S
  let F := R.codRestrict U fun x => le ⟨x.val,x.property,rfl⟩
  let A := e.toLinearMap.comp F
  refine ⟨A ∘ B,?_,?_⟩
  · have ef : LinearMap.range A = (LinearMap.range F).map e.toLinearMap :=
      LinearMap.range_comp _ _
    have rf : LinearMap.range R = (LinearMap.range F).map U.subtype :=
      LinearMap.range_comp F U.subtype
    rw [rk, Set.range_comp, ← Submodule.map_span, B.span_eq, Submodule.map_top, ef,
      ← (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq,
      ← LinearMap.range_domRestrict,rf,
      ← (Submodule.equivMapOfInjective U.subtype U.subtype_injective _).finrank_eq]
  · intro x
    have h : Fintype.linearCombination k (A ∘ B) x = A (Fintype.linearCombination k B x) := by
      simp [Fintype.linearCombination_apply, map_sum]
    rw [h,LinearMap.comp_apply,map_eq_zero_iff e.toLinearMap e.injective,
      ← Submodule.coe_eq_zero]
    rfl

theorem combination_ne {x : Fin h → k} (hx : x ≠ 0) :
    (Fintype.linearCombination k B x).val ≠ 0 := by
  intro hz
  apply hx
  have h : Fintype.linearCombination k B x = 0 := Subtype.ext hz
  rw [Fintype.linearCombination_apply] at h
  exact funext (Fintype.linearIndependent_iff.mp B.linearIndependent x h)

end Linear
end ECPoints.PowerLocal
#print axioms ECPoints.PowerLocal.read_columns
