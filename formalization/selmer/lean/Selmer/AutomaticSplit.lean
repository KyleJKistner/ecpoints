import Selmer.SwitchIntegral

/-!
# Positive cochains already split

The chart includes projectivity of its low terms. Over the finite local
coefficient ring this suffices to split their inclusions even when the
cochain modules have infinite rank. First split after residue reduction
using the socle criterion, then lift the retraction through the quotient.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PositiveQuotient
open ContinuousFibre ProjectiveTables

variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V] {m : Ideal R} {n : ℕ}

private def fieldModule (m : Ideal R) (V : Type*) [AddCommGroup V] [Module R V] :
    Module (R ⧸ m) (V ⧸ (m • (⊤ : Submodule R V))) := by
  let U := m • (⊤ : Submodule R V)
  letI : SMul (R ⧸ m) (V ⧸ U) :=
    ⟨fun a => QuotientAddGroup.lift m.toAddSubgroup (smulAddHom R (V ⧸ U)) (by
      intro r hr
      apply AddMonoidHom.ext
      intro x
      obtain ⟨v,rfl⟩ := U.mkQ_surjective x
      change r • U.mkQ v = 0
      rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (show r ∈ m from hr) Submodule.mem_top) a⟩
  exact Function.Surjective.moduleLeft (Ideal.Quotient.mk m)
    Ideal.Quotient.mk_surjective (fun _ _ => rfl)

theorem split_projective [Module.Projective R M] [Module.Projective R V]
    [m.IsMaximal] (nil : m ^ n = ⊥) (f : M →ₗ[R] V) (hf : Function.Injective f) :
    Split f := by
  let U := m • (⊤ : Submodule R M)
  let W := m • (⊤ : Submodule R V)
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  letI : Module (R ⧸ m) (M ⧸ U) := fieldModule m M
  letI : Module (R ⧸ m) (V ⧸ W) := fieldModule m V
  let q := U.mapQ W f (fun _ hx => Reduction.map_filtration f hx)
  let j : (M ⧸ U) →ₗ[R ⧸ m] (V ⧸ W) := {
    toFun := q
    map_add' := map_add q
    map_smul' := by
      intro a x
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
      exact map_smul q r x }
  have inj : Function.Injective j := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := U.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero U).mpr
      ((injective_mem nil f hf z).mpr ((Submodule.Quotient.mk_eq_zero W).mp hx))
  obtain ⟨s,hs⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let back : V →ₗ[R] (M ⧸ U) := {
    toFun := fun v => s (W.mkQ v)
    map_add' := by intro a b; rw [map_add,map_add]
    map_smul' := by
      intro a v
      rw [map_smul]
      exact map_smul s (Ideal.Quotient.mk m a) (W.mkQ v) }
  obtain ⟨g,hg⟩ := Module.projective_lifting_property U.mkQ back U.mkQ_surjective
  have h (x : M) : x - (g ∘ₗ f) x ∈ U := by
    have r : U.mkQ (g (f x)) = s (j (U.mkQ x)) := LinearMap.congr_fun hg _
    exact (Submodule.Quotient.eq U).mp (r.trans (LinearMap.congr_fun hs _)).symm
  let a := LinearEquiv.ofBijective _ (Reduction.lift_identity nil (g ∘ₗ f) h)
  exact ⟨a.symm.toLinearMap ∘ₗ g,LinearMap.ext (fun x => a.symm_apply_apply x)⟩

theorem split_terms {k G : Type*} [Field k] [Group G] [Finite R]
    [Module.Free R V] [Module.Finite R V] {L : G →* Module.End R V} {N : G → Filter G}
    {P : Positive L N} (ρ : R →+* k) (onto : Function.Surjective ρ)
    (nil : RingHom.ker ρ ^ n = ⊥) (proj : P.Terms) : SplitTerms P := by
  letI := RingHom.ker_isMaximal_of_surjective ρ onto
  letI := proj.p0
  letI := proj.p1
  letI := proj.p2
  letI : Module.Projective R (c1 R V N) := MixedModel.c1_projective ρ onto nil N
  letI : Module.Projective R (c2 R V N) := MixedModel.c2_projective ρ onto nil N
  exact ⟨split_projective nil _ P.u0.subtype_injective,
    split_projective nil _ (Submodule.inclusion_injective _),
    split_projective nil _ (Submodule.inclusion_injective _)⟩

end Selmer.PositiveQuotient

#print axioms Selmer.PositiveQuotient.split_projective
#print axioms Selmer.PositiveQuotient.split_terms
