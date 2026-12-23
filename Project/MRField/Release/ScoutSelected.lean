import MRField.Release.ScoutLocalMap
import MRField.Arch

/-!
# Use the quantifier over base changes to match a prescribed embedding

The host tests every lift to every number field over the ground field.
Modify just the chosen global lift to the embedded copy of K. The place
lift is unchanged and the composite now uses the desired prolongation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
namespace MRScout.Selected
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRField.Arch MRScout.PlaceMap
variable {k K : Type} [Field k] [Field K] [NumberField K] [Algebra k K]

section change
variable {J E L : Type} [Field J] [Field E] [Field L] [CharZero L]
  [Algebra k J] [Algebra k E]

def vary (f : SAV.Lift k K J) (a : SAV.GK K) : SAV.Lift k K J where
  base := f.base
  top := f.top.comp (SAV.galHom k a)
  comm x := by rw [AlgHom.comp_apply,SAV.galHom_apply,AlgEquiv.commutes,f.comm]

theorem adjust (f : SAV.Lift k K J) (v : SAV.Lift k J E)
    (t : AlgebraicClosure E →+* L) (j : AlgebraicClosure K →+* L)
    (h : ∀ x : K, t (algebraMap E _ (v.base (f.base x))) = j (algebraMap K _ x)) :
    ∃ a : SAV.Lift k K J, ∀ x, t ((v.comp a).top x) = j x := by
  let u := (t.comp (v.comp f).top.toRingHom).toRatAlgHom
  obtain ⟨a,ha⟩ := SAV.embeddings_differ u j.toRatAlgHom (by
    intro x
    change t ((v.comp f).top (algebraMap K _ x)) = _
    rw [(v.comp f).comm]
    exact h x)
  exact ⟨vary f a,ha⟩

end change

variable (k K)
local notation "J" => number K

def into : K →ₐ[ℚ] J :=
  (qbar.val.comp (hom K)).codRestrict (number K).toSubalgebra
    (fun x => ⟨hom K x,⟨x,rfl⟩,rfl⟩)

theorem into_spec (x : K) : inclQbar J (into K x) = iso K (algebraMap K _ x) :=
  Subtype.ext rfl

abbrev scalars : Algebra k J := ((into K).toRingHom.comp (algebraMap k K)).toAlgebra

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "v" => place J ι
local notation "H" => localGal J ι

theorem choose :
    letI := scalars k K
    ∃ f : SAV.Lift k K J, ∀ x,
      top J ι (((v).lift k).comp f |>.top x) = ι (iso K x) := by
  let := scalars k K
  let b : K →ₐ[k] J := { (into K).toRingHom with commutes' := fun _ => rfl }
  refine adjust (SAV.Lift.of b) ((v).lift k) (top J ι)
    (ι.comp (iso K).toRingEquiv.toRingHom) ?_
  intro x
  change top J ι (algebraMap _ _ (algebraMap J (v).Completion (into K x))) = ι (iso K _)
  rw [top_spec,base_spec,into_spec]

theorem down_spec (g : GK J) (x : AlgebraicClosure K) :
    iso K ((group K).symm g x) = g.val (iso K x) := by
  change iso K ((iso K).symm (g.val (iso K x))) = _
  rw [AlgEquiv.apply_symm_apply]

theorem compatible :
    letI := scalars k K
    ∃ f : SAV.Lift k K J,
      (∀ x, top J ι (((v).lift k).comp f |>.top x) = ι (iso K x)) ∧
      ∀ g : H, (((v).lift k).comp f).res (pull J ι g) = (group K).symm (resK J ι g) := by
  let := scalars k K
  obtain ⟨f,hf⟩ := choose k K ι
  refine ⟨f,hf,fun g => ?_⟩
  let a := ((v).lift k).comp f
  ext x
  apply (iso K).injective
  apply ι.injective
  rw [down_spec,coe_resK,resQ_apply,← hf]
  change top J ι (a.top (a.res (pull J ι g) x)) = _
  rw [a.res_spec,pull_spec]
  exact congrArg g.val (hf x)

end MRScout.Selected
#print axioms MRScout.Selected.compatible
