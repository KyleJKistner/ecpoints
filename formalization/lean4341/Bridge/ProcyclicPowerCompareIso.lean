import Bridge.ProcyclicPowerCompareGeneric
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.SurjFlat

/-!
# A geometric bijection realized by a group morphism is an isomorphism

For abelian varieties the morphism is proper and surjective, hence
flat by the group translation argument. Universal injectivity gives
finiteness. The characteristic-zero generic-fibre calculation then
gives rank one.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

namespace ECPoints.Global.CyclotomicVariety.Push
open CategoryTheory AlgebraicGeometry SAV
open scoped MonObj

open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] (A B : AbVar k)
  (f : A.sch ⟶ B.sch) [hf : IsMonHom f]

theorem flat_surjective [Surjective f.left] : Flat f.left := by
  have : IsSFT A.sch.hom := AGp.isSFT_of_over_field _
  have : IsSFT B.sch.hom := AGp.isSFT_of_over_field _
  let G := AGp.fromCommOver A.sch
  let H := AGp.fromCommOver B.sch
  let u : G.over ⟶ H.over := f
  have hG : (G.overGrp : GrpObj A.sch) = A.group := AGp.overGrp_fromCommOver _
  have hH : (H.overGrp : GrpObj B.sch) = B.group := AGp.overGrp_fromCommOver _
  have hm : IsMonHom u := by
    change @IsMonHom _ _ _ _ _ G.overGrp.toMonObj H.overGrp.toMonObj f
    rw [hG,hH]
    exact hf
  obtain ⟨v,hv⟩ := AGp.exists_asOver u
  have := GeometricallyIntegral.isIntegral_of_subsingleton B.sch.hom
  have : IsReduced H.alg.X := inferInstanceAs (IsReduced B.sch.left)
  have : Surjective v.alg.hom := by
    rw [← AGp.asOver_left,hv]
    exact inferInstanceAs (Surjective f.left)
  change Flat u.left
  rw [← hv,AGp.asOver_left]
  exact v.flat_surjective


variable [CharZero k] (h : Function.Bijective (point A B f (AlgebraicClosure k)))

include h in
theorem iso_of_point : IsIso f := by
  have := proper_left A B f
  have := universallyInjective_of_point A B f h.1
  have := surjective_of_point A B f h.2
  have := flat_surjective A B f
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.sch.hom
  have := GeometricallyIntegral.isIntegral_of_subsingleton B.sch.hom
  have : IsFinite f.left := IsFinite.of_isProper_of_locallyQuasiFinite _
  have := LocallyOfFiniteType.isLocallyNoetherian B.sch.hom
  have : LocallyOfFinitePresentation f.left := by infer_instance
  have : IsIso ((Over.forget _).map f) := iso_of_finite_flat_radicial f.left B.sch.hom
  exact isIso_of_reflects_iso f (Over.forget _)

def asIsoOfPoint (h : Function.Bijective (point A B f (AlgebraicClosure k))) :
    A.sch ≅ B.sch :=
  letI := iso_of_point A B f h
  asIso f

instance asIsoOfPoint_group
    (h : Function.Bijective (point A B f (AlgebraicClosure k))) :
    IsMonHom (asIsoOfPoint A B f h).hom := hf

end ECPoints.Global.CyclotomicVariety.Push

#print axioms ECPoints.Global.CyclotomicVariety.Push.flat_surjective
#print axioms ECPoints.Global.CyclotomicVariety.Push.iso_of_point
#print axioms ECPoints.Global.CyclotomicVariety.Push.asIsoOfPoint
