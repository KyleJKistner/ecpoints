import MRField.Release.QACornerBase
import MRField.Release.QACornerSelected
import OAI.NumberTheory.ShaAV.Place.Extension

/-! Reducing the host quantifier over all number fields and lifts
to one embedded copy of the global field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7600
namespace QACorner.Kummer
open MRField MRField.Orbit SAV Function
variable {k K : Type} [Field k] [Field K] [NumberField K] [Algebra k K]
    (A : AbVar k) {p t : ℕ} [Fact p.Prime]
    (φ : GK K →* Indices p t) (hc : IsLocallyConstant φ)
    {z : GK K → Change.fibre A p t K}

omit [NumberField K] in
theorem all_lifts {J : Type} [Field J] [NumberField J] [Algebra k J]
    (i : Lift k K J) (bij : Bijective i.base)
    (crossed : (Change.model A φ hc).crossed z)
    (h : ∀ v : Place J, z ∈ Change.test A φ hc ((v.lift k).comp i)) :
    z ∈ Change.allowed A φ hc := by
  refine ⟨crossed,?_⟩
  intro B _ _ _ j v
  let e := AlgEquiv.ofBijective i.base bij
  let u := j.base.comp e.symm.toAlgHom
  obtain ⟨w,s,hs⟩ := SAV.exists_place_map u v
  have base : ((Lift.of s).comp ((w.lift k).comp i)).base = ((v.lift k).comp j).base := by
    apply AlgHom.ext
    intro x
    change s (algebraMap J _ (i.base x)) = algebraMap B _ (j.base x)
    rw [hs]
    exact congrArg (fun y => algebraMap B _ (j.base y)) (e.symm_apply_apply x)
  exact change_lift A φ hc _ _ base crossed (comp A φ hc _ _ (h w))

open MRField.Arch MRScout MRScout.Selected
local notation "𝓚" => number K

abbrev copyLift (k K : Type) [Field k] [Field K] [NumberField K] [Algebra k K] :=
  letI := scalars k K
  Lift.of (show K →ₐ[k] number K from { (into K).toRingHom with commutes' := fun _ => rfl })

theorem copy_bijective : letI := scalars k K; Bijective (copyLift k K).base := by
  let := scalars k K
  refine ⟨(copyLift k K).base.injective,fun x => ?_⟩
  obtain ⟨y,⟨z,rfl⟩,hy⟩ := x.property
  exact ⟨z,Subtype.ext hy⟩

theorem same_base (i : Point) :
    letI := scalars k K
    (completion k K i.2).base = (((PlaceMap.place 𝓚 i.2).lift k).comp (copyLift k K)).base := by
  let := scalars k K
  let v := PlaceMap.place 𝓚 i.2
  apply AlgHom.ext
  intro x
  change (completion k K i.2).base x = algebraMap 𝓚 v.Completion (into K x)
  apply (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective
  apply (PlaceMap.top 𝓚 i.2).injective
  rw [← Lift.comm,PlaceMap.top_spec,PlaceMap.base_spec,into_spec]
  exact (compatible k K i.2).choose_spec.1 _

variable [NumberField k]

theorem finite_places (a b : Point)
    (crossed : (Change.model A φ hc).crossed z)
    (h : ∀ i ∈ Point.places K a b, z ∘ Point.map K i ∈ (rule A φ hc i).test)
    (v : OAI.NumberTheory.Transcendence.Arith.FinPlace 𝓚) :
    letI := scalars k K
    z ∈ Change.test A φ hc (((Place.finite v).lift k).comp (copyLift k K)) := by
  let := scalars k K
  obtain ⟨i,hi,rfl⟩ := Point.cover a b v
  exact change_lift A φ hc _ _ (same_base (k := k) (K := K) i) crossed
    ((selected A φ hc i z).mp (h i hi))

end QACorner.Kummer
#print axioms QACorner.Kummer.all_lifts
#print axioms QACorner.Kummer.copy_bijective
#print axioms QACorner.Kummer.same_base
#print axioms QACorner.Kummer.finite_places
