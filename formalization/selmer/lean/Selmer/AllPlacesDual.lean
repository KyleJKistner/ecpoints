import Selmer.AllPlaces

/-!
# Transport of the dual quotient along inflation

This equivalence can be composed directly with the specialized matrix
comparison. It uses no finiteness or extension property of the character
target.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.AllPlaces
open Duality Boundary ContinuousFibre

variable {R : Type*} [CommRing R] [StarRing R]

section Characters
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
  (e : X ≃ₗ[R] Y) (U : Type*) [AddCommGroup U]

/-- Characters are transported by precomposition with the inverse. -/
def characters : StarDual X U ≃ₗ[R] StarDual Y U where
  toFun χ := AddMonoidHom.comp χ e.symm.toLinearMap.toAddMonoidHom
  invFun ψ := AddMonoidHom.comp ψ e.toLinearMap.toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' r χ := by
    apply DFunLike.ext
    intro y
    change χ (star r • e.symm y) = χ (e.symm (star r • y))
    rw [map_smul e.symm]
  left_inv χ := DFunLike.ext _ _ fun x => congrArg χ (e.symm_apply_apply x)
  right_inv ψ := DFunLike.ext _ _ fun y => congrArg ψ (e.apply_symm_apply y)

def charactersMod (r : R) : ModScalar (StarDual X U) r ≃ₗ[R] ModScalar (StarDual Y U) r :=
  Submodule.Quotient.equiv _ _ (characters e U) (by
    let f := characters e U
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨f x,(map_smul f r x).symm⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := f.surjective z
      exact ⟨r • x,⟨x,rfl⟩,map_smul f r x⟩)

end Characters

namespace Cover
variable {Γ Λ D I J S V : Type*} [Group Γ] [Group Λ]
  [AddCommGroup D] [Module R D] [CommRing S] [AddCommGroup V] [Module S V]
  {N : Γ → Filter Γ} {M : Λ → Filter Λ} {A : Sites Γ I}
  {O : ∀ v, A.D v → Filter (A.D v)} {q : Λ →* Γ}
  {L : Γ →* Module.End S V} {B : J → Subgroup Λ}

/-- Transfer a dual quotient from the finite-site description to the
full global group with all omitted inertia conditions imposed. -/
def dual (Q : Cover q N M B) (G : Diagram A L N O) (T : Retained A O q M)
    (H : Γ →* Module.End R D) (P : ∀ v, Submodule R (FibreSubgroup.H1 (H.comp (A.loc v)) (O v)))
    (U : Type*) [AddCommGroup U] (r : R) :
    ModScalar (StarDual (GlobalTorsion.Infinite G H P) U) r ≃ₗ[R]
      ModScalar (StarDual (T.subgroup H B P) U) r :=
  charactersMod (Q.equiv G T H P) U r

end Cover
end Selmer.AllPlaces

#print axioms Selmer.AllPlaces.characters
#print axioms Selmer.AllPlaces.charactersMod
#print axioms Selmer.AllPlaces.Cover.dual
