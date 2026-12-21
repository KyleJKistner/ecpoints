import GramAudit
import Selmer.ArithDualEulerRank

/-!
# A converse to finite pairing detection

An injection to a finite dual always supplies normalized witnesses
on any projected quotient. No finite-dimensionality assumption on
the cochain representatives appears in the results.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Selmer.ArithDual.Audit
open Module LinearMap
variable {k X Y Z : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

section
variable [FiniteDimensional k Y] (B : X →ₗ[k] Y →ₗ[k] k)

theorem right_witness (h : Function.Injective B) : Function.Surjective B.flip :=
  (LinearMap.flip_injective_iff₁ (B := B.flip)).mp h

/-- A finite list of normalized evaluations separating exactly the projected part.
The columns vanish on the kernel of π by construction. -/
theorem tests_projection [FiniteDimensional k Z] (π : X →ₗ[k] Z)
    (h : Function.Injective B) :
    ∃ (x : Fin (finrank k (range π)) → X) (y : Fin (finrank k (range π)) → Y),
      (∀ i j, B (x i) (y j) = if i = j then 1 else 0) ∧
      (∀ u, π u = 0 → ∀ j, B u (y j) = 0) := by
  let b := finBasis k (range π)
  have lifts (i : Fin (finrank k (range π))) : ∃ u, π.rangeRestrict u = b i := by
    obtain ⟨u,hu⟩ := (b i).property
    exact ⟨u,Subtype.ext hu⟩
  choose x hx using lifts
  choose y hy using fun j => right_witness B h (b.coord j ∘ₗ π.rangeRestrict)
  refine ⟨x,y,?_,?_⟩
  · intro i j
    change B.flip (y j) (x i) = _
    rw [hy,comp_apply,hx,Basis.coord_apply,Basis.repr_self_apply]
  · intro u hu j
    have e : π.rangeRestrict u = 0 := Subtype.ext hu
    change B.flip (y j) u = 0
    rw [hy,comp_apply,e,map_zero]

theorem tests_full [FiniteDimensional k X] (h : Function.Injective B) :
    ∃ (x : Fin (finrank k X) → X) (y : Fin (finrank k X) → Y),
      ∀ i j, B (x i) (y j) = if i = j then 1 else 0 := by
  let b := finBasis k X
  choose y hy using fun j => right_witness B h (b.coord j)
  refine ⟨b,y,fun i j => ?_⟩
  change B.flip (y j) (b i) = _
  rw [hy,Basis.coord_apply,Basis.repr_self_apply]

end

theorem tests_image [FiniteDimensional k Y] [FiniteDimensional k Z]
    (T : X →ₗ[k] Y) (B : Y →ₗ[k] Z →ₗ[k] k) (h : Function.Injective B) :
    ∃ (x : Fin (finrank k (range T)) → X) (y : Fin (finrank k (range T)) → Z),
      ∀ i j, B (T (x i)) (y j) = if i = j then 1 else 0 := by
  have hi : Function.Injective (B.domRestrict (range T)) :=
    fun _ _ he => Subtype.ext (h he)
  obtain ⟨a,y,hp⟩ := tests_full _ hi
  choose x hx using fun i => (a i).property
  refine ⟨x,y,fun i j => ?_⟩
  rw [hx]
  exact hp i j

theorem right_nondegenerate [FiniteDimensional k Y] (B : Y →ₗ[k] Y →ₗ[k] k)
    (h : Function.Injective B) (y : Y) (e : ∀ x, B x y = 0) : y = 0 := by
  have he : finrank k Y = finrank k (Y →ₗ[k] k) := (dualEquiv k Y).finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp h
  apply (LinearMap.flip_injective_iff₁.mpr hs)
  rw [map_zero]
  exact LinearMap.ext e
end Selmer.ArithDual.Audit
#print axioms Selmer.ArithDual.Audit.tests_projection
#print axioms Selmer.ArithDual.Audit.tests_image
