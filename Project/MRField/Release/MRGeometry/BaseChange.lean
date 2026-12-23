import OAI.NumberTheory.ShaAV.Statement.AbVar
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-! # Base change as a natural identification of point groups

Giving the pullback its group law through its functor of points avoids
any choice of coordinates and makes the action on geometric points natural. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6200
namespace MRGeometry.Base
open AlgebraicGeometry CategoryTheory Opposite SAV
open scoped MonObj Classical

variable {k K : Type} [Field k] [Field K] (A : AbVar k) (j : k →+* K)

abbrev base := Spec.map (CommRingCat.ofHom j)
abbrev pulled := (Over.pullback (base j)).obj A.sch
abbrev functor := (Over.map (base j)).op ⋙ yonedaGrpObj A.sch

def represent : (functor A j ⋙ forget _).RepresentableBy (pulled A j) where
  homEquiv := ((Over.mapPullbackAdj (base j)).homEquiv _ A.sch).symm
  homEquiv_comp f g := (Over.mapPullbackAdj (base j)).homEquiv_naturality_left_symm f g

def extend : AbVar K where
  sch := pulled A j
  proper := by
    change IsProper (Limits.pullback.snd A.sch.hom (base j))
    infer_instance
  integral := by
    change GeometricallyIntegral (Limits.pullback.snd A.sch.hom (base j))
    infer_instance
  group := GrpObj.ofRepresentableBy _ (functor A j) (represent A j)

def sections (U : Over (Spec (.of K))) :
    (U ⟶ (extend A j).sch) ≃* ((Over.map (base j)).obj U ⟶ A.sch) where
  toEquiv := (represent A j).homEquiv
  map_mul' := ((yonedaGrpObjIsoOfRepresentableBy _ (functor A j) (represent A j)).hom.app
    (op U)).hom.map_mul

theorem natural {U W : Over (Spec (.of K))} (a : U ⟶ W) (x : W ⟶ (extend A j).sch) :
    sections A j U (a ≫ x) = (Over.map (base j)).map a ≫ sections A j W x :=
  (represent A j).homEquiv_comp a x

def precompose {U V : Over (Spec (.of k))} (i : U ≅ V) :
    (V ⟶ A.sch) ≃* (U ⟶ A.sch) where
  toFun x := i.hom ≫ x
  invFun x := i.inv ≫ x
  left_inv x := by simp
  right_inv x := by simp
  map_mul' := MonObj.comp_mul _

variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra K S]
    (e : S ≃+* R) (h : ∀ a : k, e (algebraMap K S (j a)) = algebraMap k R a)

def specIso : Spec (.of R) ≅ Spec (.of S) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp,← Spec.map_id]
    congr 1
    ext a
    exact e.apply_symm_apply a
  inv_hom_id := by
    rw [← Spec.map_comp,← Spec.map_id]
    congr 1
    ext a
    exact e.symm_apply_apply a

include h in
def testIso : spec k R ≅ (Over.map (base j)).obj (spec K S) :=
  Over.isoMk (specIso e) (by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap K S)) ≫ base j) =
      Spec.map (CommRingCat.ofHom (algebraMap k R))
    unfold base
    rw [← Spec.map_comp,← Spec.map_comp]
    congr 1
    ext a
    exact h a)

include h in
def points : (extend A j).Point S ≃+ A.Point R :=
  ((sections A j (spec K S)).trans (precompose A (testIso j e h))).toAdditive

include h in
theorem points_apply (x : (extend A j).Point S) :
    (points A j e h x).toMul = (testIso j e h).hom ≫ sections A j _ x.toMul := rfl

include h in
theorem points_map (u : S →ₐ[K] S) (v : R →ₐ[k] R)
    (hh : ∀ x : S, v (e x) = e (u x)) (x : (extend A j).Point S) :
    points A j e h ((extend A j).map u x) = A.map v (points A j e h x) := by
  have eq : (testIso j e h).hom ≫ (Over.map (base j)).map (specMap u) =
      specMap v ≫ (testIso j e h).hom := by
    ext1
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom u.toRingHom) =
      Spec.map (CommRingCat.ofHom v.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom)
    rw [← Spec.map_comp,← Spec.map_comp]
    congr 1
    ext a
    exact (hh a).symm
  change (testIso j e h).hom ≫ sections A j _ (specMap u ≫ x.toMul) =
    specMap v ≫ (testIso j e h).hom ≫ sections A j _ x.toMul
  rw [natural,← Category.assoc,eq,Category.assoc]

end MRGeometry.Base
#print axioms MRGeometry.Base.extend
#print axioms MRGeometry.Base.sections
#print axioms MRGeometry.Base.natural
#print axioms MRGeometry.Base.points
#print axioms MRGeometry.Base.points_map
