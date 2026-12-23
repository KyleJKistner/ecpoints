import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Three rank calculations in the residual reduction

The inputs distinguish the exact sequence at a ramified prime, the
global reciprocity constraint, and the restriction to the fixed field.
In particular, the ambient representation need not be semisimple.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Residual

section localGroups

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]

theorem count_map (f : A →+ B) :
    Nat.card A = Nat.card f.range * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

/-- For the exact sequence of invariants and boundaries
0 → A → B → C → D → 0, the ratio D/A equals C/B.
The middle terms need not be vector spaces. -/
theorem local_ratio (i : A →+ B) (f : B →+ C) (g : C →+ D)
    (hi : Function.Injective i) (e₁ : f.ker = i.range)
    (e₂ : g.ker = f.range) (hg : Function.Surjective g) :
    Nat.card D * Nat.card B = Nat.card C * Nat.card A := by
  have ei : Nat.card i.range = Nat.card A :=
    (Nat.card_congr (Equiv.ofInjective i hi)).symm
  have eg : Nat.card g.range = Nat.card D := by
    rw [AddMonoidHom.range_eq_top.mpr hg]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  rw [count_map f,count_map g,e₁,e₂,ei,eg,mul_assoc]

end localGroups

open LinearMap Module

variable {k E E' U V W : Type} [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E']
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [FiniteDimensional k E] [FiniteDimensional k E']

/-- E and E' are the old and new groups. The kernel at the old
intersection agrees with the zero singular-value subspace at the new
step. The singular values vanish against the old dual localization. -/
theorem one_step [FiniteDimensional k V] (loc : E →ₗ[k] U) (sing : E' →ₗ[k] V)
    (pair : V →ₗ[k] W) (compare : ker sing ≃ₗ[k] ker loc)
    (orth : ∀ a, pair (sing a) = 0) :
    finrank k E' + finrank k (range loc) + finrank k (range pair)
        ≤ finrank k E + finrank k V := by
  have hs : range sing ≤ ker pair := by
    rintro _ ⟨a,rfl⟩
    exact orth a
  have d := Submodule.finrank_mono hs
  have e := compare.finrank_eq
  have hl := loc.finrank_range_add_finrank_ker
  have hp := pair.finrank_range_add_finrank_ker
  have hg := sing.finrank_range_add_finrank_ker
  omega

/-- Rank bound for a family of scalar tests. The subspace on which
all tests vanish maps into a fixed inflation space; the kernel of that
map comes from a smaller old space. -/
theorem restriction_rank [FiniteDimensional k V]
    (tests : E →ₗ[k] W) (project : E →ₗ[k] U) (smaller : E' →ₗ[k] E)
    (inflate : V →ₗ[k] U) (small : ker project ≤ range smaller)
    (van : ∀ x ∈ ker tests, project x ∈ range inflate) :
    finrank k E ≤ finrank k (range tests) + finrank k E' + finrank k V := by
  let f := project.comp (ker tests).subtype
  have hr : range f ≤ range inflate := by
    rintro _ ⟨x,rfl⟩
    exact van x x.property
  have h₁ := (Submodule.finrank_mono hr).trans inflate.finrank_range_le
  let j : ker f →ₗ[k] E := (ker tests).subtype.comp (ker f).subtype
  have hj : Function.Injective j :=
    (ker tests).subtype_injective.comp (ker f).subtype_injective
  have hsub : range j ≤ range smaller := by
    rintro _ ⟨x,rfl⟩
    exact small (show project (j x) = 0 from x.property)
  have h₂ := (Submodule.finrank_mono hsub).trans smaller.finrank_range_le
  rw [LinearMap.finrank_range_of_inj hj] at h₂
  have ht := tests.finrank_range_add_finrank_ker
  have hf := f.finrank_range_add_finrank_ker
  omega

end MRChecks.Residual
#print axioms MRChecks.Residual.local_ratio
#print axioms MRChecks.Residual.one_step
#print axioms MRChecks.Residual.restriction_rank
