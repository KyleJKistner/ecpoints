import Bridge.ProcyclicSchemePush
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
# Passing from one geometric fibre to every algebraically closed extension

A proper map hits every point if it hits a dense family. Applied also
to the diagonal, this gives universal injectivity without inferring
reducedness of a kernel or treating a set-theoretic inverse as a morphism.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

namespace ECPoints.Global.CyclotomicVariety.Push
open CategoryTheory AlgebraicGeometry SAV
open scoped MonObj

open CategoryTheory.Limits

variable {k : Type} [Field k]
local notation "Kb" => AlgebraicClosure k

private lemma geometric_sur {X Y : Scheme.{0}} (φ : X ⟶ Y) [IsProper φ]
    (π : Y ⟶ Sp k) [LocallyOfFiniteType π]
    (h : ∀ y : Sp Kb ⟶ Y, y ≫ π = Sp.map (algebraMap k Kb) → ∃ x : Sp Kb ⟶ X, x ≫ φ = y) :
    Surjective φ := by
  let i := Sp.pt (algebraMap k Kb)
  have hd := π.denseRange_geom i
  have e : Set.range (fun p : π.fiberPt i => p.val.support) ⊆ Set.range φ := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨x,hx⟩ := h p.val.hom (congrArg Scheme.pt.hom p.property)
    exact ⟨x (IsLocalRing.closedPoint Kb), congrArg (fun g : Sp Kb ⟶ Y => g (IsLocalRing.closedPoint Kb)) hx⟩
  exact ⟨fun y => (closure_minimal e φ.isClosedMap.isClosed_range) (hd y)⟩

variable (A B : AbVar k) (f : A.sch ⟶ B.sch) [IsMonHom f]

omit [IsMonHom f] in
lemma proper_left : IsProper f.left := by
  have : IsProper (f.left ≫ B.sch.hom) := by rw [Over.w f]; infer_instance
  exact IsProper.of_comp f.left B.sch.hom


def asPoint {K : Type} [Field K] [Algebra k K]
    (x : Sp K ⟶ A.sch.left) (hx : x ≫ A.sch.hom = Sp.map (algebraMap k K)) :
    A.Point K := Additive.ofMul (Over.homMk x hx)

lemma surjective_of_point
    (h : Function.Surjective (point A B f Kb)) : Surjective f.left := by
  have := proper_left A B f
  refine geometric_sur f.left B.sch.hom ?_
  intro y hy
  obtain ⟨x,hx⟩ := h (asPoint B y hy)
  exact ⟨(Additive.toMul x).left,congrArg (fun t : B.Point Kb => (Additive.toMul t).left) hx⟩

lemma universallyInjective_of_point
    (h : Function.Injective (point A B f Kb)) : UniversallyInjective f.left := by
  have := proper_left A B f
  apply (UniversallyInjective.iff_diagonal _).mpr
  refine geometric_sur _ (pullback.fst f.left f.left ≫ A.sch.hom) ?_
  intro y hy
  let x₁ := y ≫ pullback.fst f.left f.left
  let x₂ := y ≫ pullback.snd f.left f.left
  have hx₁ : x₁ ≫ A.sch.hom = Sp.map (algebraMap k Kb) := (Category.assoc ..).trans hy
  have hx : x₁ ≫ f.left = x₂ ≫ f.left := by
    unfold x₁ x₂
    rw [Category.assoc,pullback.condition,Category.assoc]
  have hx₂ : x₂ ≫ A.sch.hom = Sp.map (algebraMap k Kb) := by
    rw [← hx₁,← Over.w f,← Category.assoc,← hx,Category.assoc]
  have he : x₁ = x₂ := by
    refine congrArg (fun t : A.Point Kb => (Additive.toMul t).left)
      (@h (asPoint A x₁ hx₁) (asPoint A x₂ hx₂) ?_)
    apply Additive.toMul.injective
    exact Over.OverMorphism.ext hx
  exact ⟨x₁,pullback.hom_ext
    (by rw [Category.assoc,pullback.diagonal_fst,Category.comp_id])
    (by rw [Category.assoc,pullback.diagonal_snd,Category.comp_id]; exact he)⟩


theorem point_bijective (h : Function.Bijective (point A B f Kb))
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] : Function.Bijective (point A B f K) := by
  constructor
  · intro x y he
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    have hiff : UniversallyInjective f.left ↔ ∀ (T : Type) [Field T],
        Function.Injective (fun g : Sp T ⟶ A.sch.left => g ≫ f.left) :=
      (tfae_universallyInjective f.left).out 1 2
    exact hiff.mp (universallyInjective_of_point A B f h.1) K
      (congrArg (fun t : B.Point K => (Additive.toMul t).left) he)
  · have := proper_left A B f
    have := surjective_of_point A B f h.2
    intro y
    let y' : B.sch.left.pt K := ⟨(Additive.toMul y).left⟩
    obtain ⟨x,hx⟩ := (f.left.ac_surjective y')
    have hx' : x.hom ≫ f.left = (Additive.toMul y).left := congrArg Scheme.pt.hom hx
    have hw : x.hom ≫ A.sch.hom = Sp.map (algebraMap k K) := by
      rw [← Over.w f,← Category.assoc,hx']
      exact Over.w _
    refine ⟨asPoint A x.hom hw,?_⟩
    apply Additive.toMul.injective
    exact Over.OverMorphism.ext hx'

end ECPoints.Global.CyclotomicVariety.Push

#print axioms ECPoints.Global.CyclotomicVariety.Push.surjective_of_point
#print axioms ECPoints.Global.CyclotomicVariety.Push.universallyInjective_of_point
#print axioms ECPoints.Global.CyclotomicVariety.Push.point_bijective
