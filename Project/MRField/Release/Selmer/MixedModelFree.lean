import MRField.Release.Selmer.ProjectiveTablesReduction
import MRField.Release.Selmer.ResidualSplitting

/-!
# Locally constant cochains over finite local rings

Lift a basis modulo the nilpotent maximal ideal. A finite family of
cochains factors through its joint finite image. The functions on that
image form a projective module, so any relation among the lifts can
be raised one step in the ideal filtration. This proves freeness without
a coefficient field, even on an infinite domain with arbitrary filters.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedModel
open ContinuousFibre Primitive ResidualSplitting

variable {E U M : Type*} [CommRing E] [AddCommGroup U] [Module E U]
  [AddCommGroup M] [Module E M] [Finite E] {m : Ideal E}
  {n : ℕ} (nil : m ^ n = ⊥) {f : U →ₗ[E] M} (hf : Reduction.BijectiveMod m f)

include hf nil in
theorem onto_of_nil : Function.Surjective f := by
  intro z
  have approx (i : ℕ) : ∃ x, z - f x ∈ m ^ i • (⊤ : Submodule E M) := by
    induction i with
    | zero => exact ⟨0,by simp [Ideal.one_eq_top]⟩
    | succ i ih =>
      obtain ⟨x,hx⟩ := ih
      letI := Fintype.ofFinite ↥(m ^ i)
      obtain ⟨y,hy⟩ := ProjectiveTables.ideal_expansion _ hx
      choose u hu using fun j => hf.2 (y j)
      refine ⟨x + ∑ j, j.val • u j,?_⟩
      rw [map_add,← sub_sub,← hy,map_sum]
      simp only [map_smul,← Finset.sum_sub_distrib,← smul_sub]
      rw [pow_succ,Submodule.mul_smul]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul j.property (hu j)
  obtain ⟨x,hx⟩ := approx n
  rw [nil,Submodule.bot_smul,Submodule.mem_bot,sub_eq_zero] at hx
  exact ⟨x,hx.symm⟩

variable {G V : Type*} [AddCommGroup V] [Module E V] {N : G → Filter G}

omit [Finite E] in
private theorem factor [Finite V] [Module.Projective E V]
    {J : Type*} [Fintype J] (c : J → c1 E V N)
    (f : U →ₗ[E] c1 E V N) (onto : Function.Surjective f) :
    ∃ g : (c1 E V N) →ₗ[E] U, ∀ j, f (g (c j)) = c j := by
  let s : G → J → V := fun x j => (c j).val x
  let Q := Set.range s
  let q : G → Q := fun x => ⟨s x,x,rfl⟩
  letI := Fintype.ofFinite ↥Q
  letI : Module.Projective E (↥Q → V) := ProjectiveTables.pi_module _
  have lc (x : G) : ∀ᶠ y in N x, q y = q x := by
    have h (j : J) : ∀ᶠ y in N x, s y j = s x j := (c j).property x
    exact (ProjectiveTables.eventually_coords h).mono fun _ e => Subtype.ext e
  let b : (↥Q → V) →ₗ[E] c1 E V N := {
    toFun := fun v => ⟨v ∘ q, fun x => (lc x).mono fun _ e => congrArg v e⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let a : (c1 E V N) →ₗ[E] (↥Q → V) := {
    toFun := fun v t => v.val t.property.choose
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  obtain ⟨g,hg⟩ := Module.projective_lifting_property f b onto
  refine ⟨g.comp a,fun j => ?_⟩
  change (f.comp g) (a (c j)) = c j
  rw [hg]
  apply Subtype.ext
  exact funext fun x => congrFun (q x).property.choose_spec j

include nil in
theorem c1_free [Finite V] [Module.Projective E V] [m.IsMaximal] (N : G → Filter G) :
    Module.Free E (c1 E V N) := by
  obtain ⟨α,u,hs⟩ := sections_exist m (LinearMap.id (R := E) (M := ↥(c1 E V N)))
  have onto := onto_of_nil nil (f := u) ⟨hs.indep,hs.span⟩
  have inj : Function.Injective u := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have step (i : ℕ) : x ∈ m ^ i • (⊤ : Submodule E (α →₀ E)) := by
      induction i with
      | zero => simp [Ideal.one_eq_top]
      | succ i ih =>
        letI := Fintype.ofFinite ↥(m ^ i)
        obtain ⟨v,hv⟩ := ProjectiveTables.ideal_expansion _ ih
        obtain ⟨g,hg⟩ := factor (fun j => u (v j)) u onto
        have e : x - g (u x) ∈ m ^ (i+1) • (⊤ : Submodule E (α →₀ E)) := by
          rw [← hv,map_sum,map_sum,pow_succ,Submodule.mul_smul]
          simp only [map_smul,← Finset.sum_sub_distrib,← smul_sub]
          apply Submodule.sum_mem
          intro j _
          apply Submodule.smul_mem_smul j.property
          apply hs.indep
          rw [map_sub,hg,sub_self,map_zero]
          exact Submodule.zero_mem _
        simpa [hx] using e
    simpa [nil] using step n
  exact Module.Free.of_equiv (LinearEquiv.ofBijective u ⟨inj,onto⟩)

theorem c1_projective {k : Type*} [Field k] [Module.Free E V] [Module.Finite E V]
    (ρ : E →+* k) (onto : Function.Surjective ρ) {n : ℕ}
    (nil : RingHom.ker ρ ^ n = ⊥) (N : G → Filter G) :
    Module.Projective E (c1 E V N) := by
  letI := RingHom.ker_isMaximal_of_surjective ρ onto
  letI : Finite V := Finite.of_equiv _ (Module.Free.chooseBasis E V).equivFun.symm.toEquiv
  letI : Module.Free E (c1 E V N) := c1_free nil N
  infer_instance

end Selmer.MixedModel

#print axioms Selmer.MixedModel.c1_free
#print axioms Selmer.MixedModel.c1_projective
