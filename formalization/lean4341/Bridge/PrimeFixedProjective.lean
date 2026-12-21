import Selmer.ConstantPositive
import Selmer.PositiveQuotientShort
import Selmer.LocalCharts

/-!
# Projectivity of constant positive terms

A compatible section over the residue field suffices. Lift any
basis, even an infinite basis of continuous cochains, and use the
archive's splitting criterion for independent reductions. This
avoids choosing new local generators on the smaller support.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 4200

namespace ECPoints.Global.Prime.Excision.Constants
open Selmer Boundary ContinuousFibre Primitive ResidualRows
open Module Function PositiveQuotient ConstantPositive
open scoped Classical
variable {k R W V : Type*} [Field k] [CommRing R]
  [AddCommGroup W] [Module k W] [AddCommGroup V] [Module R V]
  (ι : k →+* R) (i : W →+ V) (sm : ∀ a x, i (a • x) = ι a • i x)
  (U : Submodule k W)

section Basis

variable {I : Type*} (b : Basis I k U)
def lifted (R : Type*) [CommRing R] [Module R V] : (I →₀ R) →ₗ[R] V :=
  (Finsupp.basisSingleOne (R := R) (ι := I)).constr R fun j => i (b j)

theorem lifted_col (j : I) :
    lifted i U b R (Finsupp.basisSingleOne j) = i (b j) :=
  Basis.constr_basis _ _ _ _

include sm in
theorem lifted_range : (lifted i U b R).range = extend R i U := by
  rw [← span_columns Finsupp.basisSingleOne]
  simp only [lifted_col]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨b j,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change i x.val ∈ Submodule.span R (Set.range (fun j => i (b j)))
    induction b.mem_span x using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,rfl⟩ := hw
      exact Submodule.subset_span ⟨j,rfl⟩
    | zero =>
      rw [Submodule.coe_zero,map_zero]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [Submodule.coe_add,map_add]
      exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      rw [Submodule.coe_smul_of_tower,sm]
      exact Submodule.smul_mem _ _ hy

theorem independent (p : V →+ W) (back : ∀ x, p (i x) = x) :
    LinearIndependent k (fun j => p (lifted i U b R (Finsupp.basisSingleOne j))) := by
  simp only [lifted_col,back]
  exact b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr U.subtype_injective)

end Basis

variable {φ : R →+* k} (onto : Surjective φ) {n : ℕ} (nil : RingHom.ker φ ^ n = ⊥)
  (p : V →+ W) (ps : ∀ a x, p (a • x) = φ a • p x) (back : ∀ x, p (i x) = x)

include sm onto nil ps back in
theorem projective_zero [Module.Projective R V] : Module.Projective R (extend R i U) := by
  let b := Basis.ofVectorSpace k U
  have spl := split_of_independent onto nil p ps Finsupp.basisSingleOne
    (lifted i U b R) (independent i U b p back)
  rw [← lifted_range ι i sm U b]
  exact Module.Projective.of_equiv (LinearEquiv.ofInjective _ spl.injective)

include sm onto nil ps back in
theorem projective_one [Finite R] [Module.Free R V] [Module.Finite R V]
    {G : Type*} {N : G → Filter G} (A : Submodule k (G → W))
    (hc : ∀ x ∈ A, LC₁ N x) :
    Module.Projective R (extend R (i.compLeft G) A) := by
  let b := Basis.ofVectorSpace k A
  let f := lifted (i.compLeft G) A b R
  have h := lifted_range ι (i.compLeft G) (fun a x => funext fun g => sm a (x g)) A b
  have cont (y) : LC₁ N (f y) := by
    have sub : extend R (i.compLeft G) A ≤ c1 R V N := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩ g
      exact (hc x.val x.property g).mono fun _ eq => congrArg i eq
    exact sub (h ▸ (LinearMap.mem_range_self f y))
  have ind := independent (R := R) (i.compLeft G) A b (p.compLeft G)
    (fun x => funext fun g => back (x g))
  have spl := split_one onto nil p ps Finsupp.basisSingleOne f cont ind
  have inj : Injective f := fun _ _ h => spl.injective (Subtype.ext h)
  rw [← h]
  exact Module.Projective.of_equiv (LinearEquiv.ofInjective _ inj)

theorem extend_bot : extend R i (⊥ : Submodule k W) = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  change i x.val ∈ _
  rw [(Submodule.mem_bot k).mp x.property,map_zero]
  exact Submodule.zero_mem _

end ECPoints.Global.Prime.Excision.Constants

#print axioms ECPoints.Global.Prime.Excision.Constants.projective_zero
#print axioms ECPoints.Global.Prime.Excision.Constants.projective_one
