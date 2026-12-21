import Selmer.KummerControlRank
import Selmer.AutomaticSplit

/-!
# Bases of both reduced positive terms

For any minimal integral presentation, reduction of the actual chosen
lifts supplies bases of the positive cochain images. Over a finite local
coefficient ring the inclusions split.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerControl
open Filter Primitive Bar ContinuousFibre FibreSubgroup

variable {R S X Y I V : Type*} [CommRing R] [CommRing S] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup V] [Module S V]

section Image

variable (ρ : R →+* S) (onto : Function.Surjective ρ) (p : X →+ V)
  (smul : ∀ r x, p (r • x) = ρ r • p x) (e : Basis I R X)
  (U : Submodule S V) (image : ∀ y, y ∈ U ↔ ∃ x, p x = y)
  (ind : LinearIndependent S (fun i => p (e i)))

include onto smul image in
theorem span_reduced : Submodule.span S (Set.range (fun i => p (e i))) = U := by
  letI : RingHomSurjective ρ := ⟨onto⟩
  let f : X →ₛₗ[ρ] V := { toFun := p, map_add' := map_add p, map_smul' := smul }
  have h : (⊤ : Submodule R X).map f = U := by
    ext y
    rw [Submodule.mem_map,image]
    simp only [Submodule.mem_top,true_and]
    rfl
  rw [← e.span_eq,Submodule.map_span,← Set.range_comp] at h
  exact h

def reducedBasis : Basis I S U :=
  (Basis.span ind).map (LinearEquiv.ofEq _ _ (span_reduced ρ onto p smul e U image))

theorem reducedBasis_apply (i : I) :
    (reducedBasis ρ onto p smul e U image ind i).val = p (e i) := by
  rw [reducedBasis,Basis.map_apply,LinearEquiv.coe_ofEq_apply,Basis.span_apply]

end Image

namespace Presentation.Lift

variable {G T : Type*} [Group G] [AddCommGroup T] [Module R T]
  {π : R} {L : G →* Module.End R T} {N : G → Filter G}
  {P : Submodule R (H π L N)} {A : Lattice π L N} {D : Presentation P X Y}
  {m : ℕ} {L' : G →* Module.End S V}
  (U : D.Lift A) (min : D.Minimal) (Q : Level π m L L') (kill : Q.ρ (π ^ m) = 0)

def basisZero (e : Basis I R X) : Basis I S (U.positive Q).u0 :=
  reducedBasis Q.ρ Q.surj (Q.p.comp U.a.toAddMonoidHom)
    (fun r x => by change Q.p (U.a (r • x)) = _; rw [map_smul,Q.smul]; rfl)
    e _ (fun _ => Iff.rfl) (U.independent_zero min Q kill e)

theorem basisZero_apply (e : Basis I R X) (i : I) :
    (U.basisZero min Q kill e i).val = Q.p (U.a (e i)) := by
  rw [basisZero,reducedBasis_apply]
  rfl

def basisOne (e : Basis I R Y) : Basis I S (U.positive Q).u1 :=
  reducedBasis Q.ρ Q.surj
    ((Q.p.compLeft G).comp ((Z π L N).subtype ∘ₗ U.b).toAddMonoidHom)
    (fun r y => by
      funext g
      change Q.p ((U.b (r • y)).val g) = _
      rw [map_smul]
      exact Q.smul r ((U.b y).val g))
    e _ (fun _ => Iff.rfl) (U.independent_one min Q kill e)

theorem basisOne_apply (e : Basis I R Y) (i : I) (g : G) :
    (U.basisOne min Q kill e i).val g = Q.p ((U.b (e i)).val g) := by
  rw [basisOne,reducedBasis_apply]
  rfl

variable {J : Type*}

include min kill in
theorem terms (e : Basis I R X) (u : Basis J R Y) : (U.positive Q).Terms := by
  refine ⟨Module.Projective.of_basis (U.basisZero min Q kill e),
    Module.Projective.of_basis (U.basisOne min Q kill u),?_,?_⟩
  · change Module.Projective S (⊥ : Submodule S (G → G → V))
    infer_instance
  · change Module.Projective S (⊥ : Submodule S (G → G → G → V))
    infer_instance

include min kill in
theorem splitTerms [Finite S] [Module.Free S V] [Module.Finite S V]
    {k : Type*} [Field k] {n : ℕ} (ρ : S →+* k) (onto : Function.Surjective ρ)
    (nil : RingHom.ker ρ ^ n = ⊥) (e : Basis I R X) (u : Basis J R Y) :
    PositiveQuotient.SplitTerms (U.positive Q) :=
  PositiveQuotient.split_terms ρ onto nil (U.terms min Q kill e u)

end Presentation.Lift
end Selmer.KummerControl

#print axioms Selmer.KummerControl.Presentation.Lift.basisZero_apply
#print axioms Selmer.KummerControl.Presentation.Lift.basisOne_apply
#print axioms Selmer.KummerControl.Presentation.Lift.terms
#print axioms Selmer.KummerControl.Presentation.Lift.splitTerms
