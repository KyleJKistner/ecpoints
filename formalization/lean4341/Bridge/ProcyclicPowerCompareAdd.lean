import Bridge.ProcyclicPowerCompareGeom

/-!
# An additive map realized by a morphism automatically respects the group law

The test over one algebraic closure suffices for maps of abelian varieties.
The product is reduced by geometric reducedness over the field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

namespace ECPoints.Global.CyclotomicVariety.Push
open CategoryTheory AlgebraicGeometry SAV
open scoped MonObj

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {k : Type} [Field k] (A B : AbVar k)
local notation "Kb" => AlgebraicClosure k

private lemma over_ext (P : Over (Sp k)) [IsReduced P.left] [LocallyOfFiniteType P.hom]
    {f g : P ⟶ B.sch} (h : ∀ x : SAV.spec k Kb ⟶ P, x ≫ f = x ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  refine Scheme.Hom.ext_geom B.sch.hom ((Over.w f).trans (Over.w g).symm)
    P.hom (Sp.pt (algebraMap k Kb)) ?_
  intro p
  apply Scheme.pt.ext
  exact congrArg (fun t : SAV.spec k Kb ⟶ B.sch => t.left)
    (h (Over.homMk p.val.hom (congrArg Scheme.pt.hom p.property)))

def raw (f : A.sch ⟶ B.sch) (x : A.Point Kb) : B.Point Kb :=
  Additive.ofMul (Additive.toMul x ≫ f)

theorem group_of_additive (f : A.sch ⟶ B.sch) (u : A.Point Kb →+ B.Point Kb)
    (h : ∀ x, raw A B f x = u x) : IsMonHom f := by
  constructor
  · have : IsReduced (𝟙_ (Over (Sp k))).left := inferInstanceAs (IsReduced (Sp k))
    have : LocallyOfFiniteType (𝟙_ (Over (Sp k))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Sp k)))
    apply over_ext B
    intro x
    rw [← Category.assoc,MonObj.one_eq_one,MonObj.one_eq_one,MonObj.comp_one,MonObj.comp_one]
    exact (h 0).trans (map_zero u)

  · have := GeometricallyIntegral.isIntegral_of_subsingleton A.sch.hom
    have := LocallyOfFiniteType.isLocallyNoetherian A.sch.hom
    have : IsReduced (A.sch ⊗ A.sch).left :=
      inferInstanceAs (IsReduced (Limits.pullback A.sch.hom A.sch.hom))
    have : LocallyOfFiniteType (A.sch ⊗ A.sch).hom :=
      inferInstanceAs (LocallyOfFiniteType
        (Limits.pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom))
    apply over_ext B
    intro x
    rw [← Category.assoc,MonObj.mul_eq_mul,MonObj.mul_eq_mul,MonObj.comp_mul,← Category.assoc,
      MonObj.comp_mul,Category.assoc,tensorHom_fst,Category.assoc,tensorHom_snd,
      ← Category.assoc,← Category.assoc]
    let y : A.Point Kb := Additive.ofMul (x ≫ fst A.sch A.sch)
    let z : A.Point Kb := Additive.ofMul (x ≫ snd A.sch A.sch)
    change raw A B f (y+z) = raw A B f y + raw A B f z
    rw [h,h,h,map_add]

end ECPoints.Global.CyclotomicVariety.Push

#print axioms ECPoints.Global.CyclotomicVariety.Push.group_of_additive
