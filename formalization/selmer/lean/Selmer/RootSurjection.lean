import Selmer.RootDescent
/-!
# Local reduction from roots of unity and the fixed-field criterion

The separation test is independent of the cohomology class. It asks
that open normal finite quotients act faithfully on their fixed fields.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre FibreSubgroup Bar

variable {Γ R k : Type*} [Group Γ] [CommRing R] [Field k]
  {θ : R →+* k} {ω : Γ →* R} {χ : Γ →* k} {N : Γ → Filter Γ}
  {p b : ℕ}

structure LocalRoots (θ : R →+* k) (ω : Γ →* R) (χ : Γ →* k)
    (N : Γ → Filter Γ) (p b : ℕ) where
  F : Type
  [fieldF : Field F]
  A : Γ →* (F ≃+* F)
  roots : Roots θ ω χ N A p b
  separate : ∀ U : Subgroup Γ, U.Normal → Finite (Γ ⧸ U) → (U : Set Γ) ∈ N 1 →
    ∀ g h, (∀ x, (∀ t ∈ U, A t x = x) → A g x = A h x) → g⁻¹ * h ∈ U

attribute [instance] LocalRoots.fieldF
namespace LocalRoots
variable [Finite k] (D : LocalRoots θ ω χ N p b)

include D in
theorem lift (lc : LC₁ N χ) (x : cycles (scalar χ) N) :
    ∃ z : cycles (scalar ω) N, ∀ g, θ (z.val g) = x.val g := by
  let a := fun g => D.roots.small (x.val g)
  have descent : HilbertScalar.Descent D.A a :=
    ⟨(affine x).ker,inferInstance,affine_finite x,fun g h e =>
      congrArg D.roots.small (affine_zero x g h e),
      D.separate _ inferInstance (affine_finite x) (affine_open x lc)⟩
  obtain ⟨y,nz,eq⟩ := HilbertScalar.primitive D.A a
    (fun _ => D.roots.nonzero _) (D.roots.law x) descent
  exact D.roots.lift_cycle x y nz eq

include D in
theorem surjective (char : ∀ g, θ (ω g) = χ g) (lc : LC₁ N χ) :
    Function.Surjective (reductionH1 char N) := by
  intro u
  obtain ⟨x,rfl⟩ := (boundaries (scalar χ) N).mkQ_surjective u
  obtain ⟨z,hz⟩ := D.lift lc x
  refine ⟨(boundaries (scalar ω) N).mkQ z,?_⟩
  change (boundaries (scalar χ) N).mkQ (oneCycle char N z) = _
  exact congrArg (boundaries (scalar χ) N).mkQ (Subtype.ext (funext hz))

end LocalRoots
end Selmer.ArithInv

#print axioms Selmer.ArithInv.LocalRoots.surjective
