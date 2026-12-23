import MRField.LocalCondition

/-!
# Restriction to the actual field cut out by a finite character
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Change
open IntermediateField InfiniteGalois
variable {k : Type} [Field k]

/-- Choose the identification of algebraic closures to respect the given
embedding of the intermediate field. -/
theorem realizes (J : IntermediateField k (AlgebraicClosure k)) :
    ∃ f : Lift k k J, f.res.range = J.fixingSubgroup := by
  have : IsAlgClosure J (AlgebraicClosure k) := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv J (AlgebraicClosure k) (AlgebraicClosure J)
  let f : Lift k k J :=
    ⟨Algebra.ofId k J,e.toAlgHom.restrictScalars k,fun x => by
      change e _ = algebraMap J _ (algebraMap k J x)
      rw [← e.commutes]
      rfl⟩
  have he (x : J) : f.top x.val = algebraMap J (AlgebraicClosure J) x := e.commutes x
  refine ⟨f,le_antisymm ?_ ?_⟩
  · rintro _ ⟨t,rfl⟩
    apply (J.mem_fixingSubgroup_iff _).mpr
    intro x hx
    apply (show Function.Injective f.top from f.top.injective)
    change f.top (f.res t (⟨x,hx⟩ : J).val) = f.top (⟨x,hx⟩ : J).val
    rw [f.res_spec,he,AlgEquiv.commutes]
  · intro g hg
    let i := e.symm.toAlgHom.restrictScalars k
    have hi (x : J) : i (algebraMap J _ x) = x.val := e.symm.commutes x
    obtain ⟨t,ht⟩ := embeddings_differ i (g.toAlgHom.comp i) (fun x => by
      rw [AlgHom.comp_apply,hi]
      exact ((J.mem_fixingSubgroup_iff g).mp hg _ x.prop).symm)
    refine ⟨t,AlgEquiv.ext fun x => ?_⟩
    have h := ht (f.top x)
    rw [← f.res_spec,AlgHom.comp_apply] at h
    change e.symm (e _) = g (e.symm (e _)) at h
    rwa [e.symm_apply_apply,e.symm_apply_apply] at h

variable [NumberField k] {G : Type} [Group G]

theorem split_ker (φ : GK k →* G) (hc : IsLocallyConstant φ) :
    ∃ J : IntermediateField k (AlgebraicClosure k), FiniteDimensional k J ∧
      ∃ f : Lift k k J, f.res.range = φ.ker := by
  let J := fixedField φ.ker
  have ho : IsClopen (φ.ker : Set (GK k)) := hc.isClopen_fiber 1
  have he : J.fixingSubgroup = φ.ker :=
    fixingSubgroup_fixedField ⟨φ.ker,ho.isClosed⟩
  obtain ⟨f,hf⟩ := realizes J
  refine ⟨J,(InfiniteGalois.isOpen_iff_finite J).mp ?_,f,hf.trans he⟩
  rw [he]
  exact ho.isOpen

end Change
end MRField
#print axioms MRField.Change.split_ker
