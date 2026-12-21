import Bridge.ProcyclicPowerCompareGeom
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# The generic fibre of a finite flat radicial map in characteristic zero

At a point of the source with field stalk, the fibre over its image
also has field stalks. Radiciality makes the topological fibre a
singleton and the residue extension purely inseparable. This gives
rank one there in characteristic zero, hence everywhere on a connected
target.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

namespace ECPoints.Global.CyclotomicVariety.Push
open CategoryTheory AlgebraicGeometry SAV
open scoped MonObj

open CategoryTheory.Limits

private lemma sep_bijective {F L : Type} [Field F] [Field L] [CharZero F] (u : F →+* L)
    (hu : u.IsPurelyInseparable) : Function.Bijective u := by
  let := u.toAlgebra
  have : IsPurelyInseparable F L := hu
  refine ⟨u.injective,fun y => ?_⟩
  obtain ⟨i,hi⟩ := (isPurelyInseparable_iff_pow_mem F 1).mp this y
  rw [one_pow,pow_one] at hi
  exact hi

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [UniversallyInjective f]

lemma radicial_bijective {k : Type} [Field k] [CharZero k] (π : Y ⟶ Sp k) (x : X) :
    IsIso (f.residueFieldMap x) := by
  let a := Sp.pre (Y.fromSpecResidueField (f x) ≫ π)
  let : Algebra k (Y.residueField (f x)) := a.toAlgebra
  have : CharZero (Y.residueField (f x)) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have hiff : UniversallyInjective f ↔
      Function.Injective f ∧ ∀ z, (f.residueFieldMap z).hom.IsPurelyInseparable :=
    (tfae_universallyInjective f).out 1 3
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (sep_bijective _ ((hiff.mp inferInstance).2 x))


private lemma field_of_quotient {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    (u : R →+* S) (hu : Function.Surjective u) (h : IsField R) : IsField S := by
  let := h.toField
  exact (RingEquiv.ofBijective u ⟨u.injective, hu⟩).symm.isField h

private lemma iso_after_epi {P Q R : Scheme.{0}} (a : P ⟶ Q) (b : Q ⟶ R)
    [Epi a] [IsIso (a ≫ b)] : IsIso b := by
  refine ⟨inv (a ≫ b) ≫ a,?_,?_⟩
  · rw [← cancel_epi a,← Category.assoc,← Category.assoc,IsIso.hom_inv_id,Category.id_comp,
        Category.comp_id]
  · rw [Category.assoc,IsIso.inv_hom_id]

lemma radicial_fibre {k : Type} [Field k] [CharZero k] (π : Y ⟶ Sp k) (x : X)
    (hx : IsField (X.presheaf.stalk x)) :
    IsIso (pullback.snd f (Y.fromSpecResidueField (f x))) := by
  let g := Y.fromSpecResidueField (f x)
  let u := pullback.fst f g
  let v := pullback.snd f g
  let l := pullback.lift (X.fromSpecResidueField x) (Spec.map (f.residueFieldMap x))
    (f.SpecMap_residueFieldMap_fromSpecResidueField x).symm
  have hu : ∀ z, u z = x := by
    intro z
    apply f.injective
    change f (pullback.fst f g z) = _
    rw [← Scheme.Hom.comp_apply,pullback.condition,Scheme.Hom.comp_apply]
    exact Y.fromSpecResidueField_apply _ _

  have : Subsingleton ↥(pullback f g) :=
    ⟨fun z w => u.injective ((hu z).trans (hu w).symm)⟩
  have : Surjective l := ⟨Function.surjective_to_subsingleton l⟩
  have : Flat l := by
    apply Flat.of_stalkMap
    intro z
    apply RingHom.Flat.of_isField
    exact field_of_quotient (u.stalkMap (l z)).hom (u.stalkMap_surjective (l z))
      (by rw [hu]; exact hx)
  have : Epi l := Flat.epi_of_flat_of_surjective l
  have : IsIso (f.residueFieldMap x) := radicial_bijective f π x
  have : IsIso (l ≫ v) := by
    have e : l ≫ v = Spec.map (f.residueFieldMap x) := pullback.lift_snd _ _ _
    rw [e]
    infer_instance
  exact iso_after_epi l v


lemma iso_of_finite_flat_radicial {k : Type} [Field k] [CharZero k] (π : Y ⟶ Sp k)
    [IsIntegral X] [PreconnectedSpace Y] [Flat f] [IsFinite f] [LocallyOfFinitePresentation f] :
    IsIso f := by
  let x := genericPoint X
  have hx : IsField (X.presheaf.stalk x) :=
    isField_stalk_of_closure_mem_irreducibleComponents X _
      (by simp [x,irreducibleComponents_eq_singleton])
  let g := Y.fromSpecResidueField (f x)
  have : IsIso (pullback.snd f g) := radicial_fibre f π x hx
  let z : Spec (Y.residueField (f x)) := IsLocalRing.closedPoint _
  apply (Scheme.Hom.isIso_iff_finrank_eq _).mpr
  funext y
  rw [f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y (g z),
    ← Scheme.Hom.finrank_pullback_snd,Scheme.Hom.finrank_eq_one_of_isIso]
  rfl

end ECPoints.Global.CyclotomicVariety.Push

#print axioms ECPoints.Global.CyclotomicVariety.Push.radicial_bijective
#print axioms ECPoints.Global.CyclotomicVariety.Push.radicial_fibre
#print axioms ECPoints.Global.CyclotomicVariety.Push.iso_of_finite_flat_radicial
