import OAI.NumberTheory.ShaAV.Statement.AbVar
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper

/-!
# Transport the ShaAV group object into the point-functor API

The underlying scheme is unchanged. The resulting natural group law
agrees with the original one on every algebra, including the algebraic
closure used for the Galois action. CoverageProper supplies projectivity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5600
namespace MRScout.Abelian
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped MonObj

variable {k : Type} [Field k] (A : SAV.AbVar k)
  {R T : Type} [CommRing R] [CommRing T]

def group : AGp (Sp k) :=
  letI : IsSFT A.sch.hom := AGp.isSFT_of_over_field A.sch
  AGp.fromCommOver A.sch

theorem abVar : (group A).AbVar :=
  (AGp.abVar_iff_of_field _).mpr ⟨A.proper,A.integral⟩

theorem groupLaw : ((group A).overGrp : GrpObj A.sch) = A.group := by
  let : IsSFT A.sch.hom := AGp.isSFT_of_over_field A.sch
  exact AGp.overGrp_fromCommOver A.sch

variable [Algebra k R] [Algebra k T]

def compare (A : SAV.AbVar k) (R : Type) [CommRing R] [Algebra k R] :
    (group A).pt (Sp.pt (algebraMap k R)) ≃+ A.Point R :=
  (AGp.fromCommOverEquiv A.sch (Sp.pt (algebraMap k R))).addEquiv

theorem base (f : R →ₐ[k] T) :
    (Sp.pt (algebraMap k R)).map f.toRingHom = Sp.pt (algebraMap k T) := by
  rw [Sp.pt_map]
  exact congrArg Sp.pt (RingHom.ext f.commutes)

theorem natural (f : R →ₐ[k] T) (x : (group A).pt (Sp.pt (algebraMap k R))) :
    compare A T ((group A).map f.toRingHom (base f) x) = A.map f (compare A R x) :=
  rfl

def on_points {B : SAV.AbVar k} (F : group A ⟶ group B)
    (R : Type) [CommRing R] [Algebra k R] : A.Point R →+ B.Point R :=
  (compare B R).toAddMonoidHom.comp
    ((F.pt (Sp.pt (algebraMap k R))).comp (compare A R).symm.toAddMonoidHom)

theorem on_points_natural {B : SAV.AbVar k} (F : group A ⟶ group B) (f : R →ₐ[k] T)
    (x : A.Point R) :
    on_points A F T (A.map f x) = B.map f (on_points A F R x) := by
  obtain ⟨x,rfl⟩ := (compare A R).surjective x
  rw [← natural A f]
  simp only [on_points,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply,F.naturality]
  exact natural B f _

def morph {B : SAV.AbVar k} (F : group A ⟶ group B) : A.sch ⟶ B.sch := F.asOver

theorem map_morph {B : SAV.AbVar k} (F : group A ⟶ group B) (x : A.Point R) :
    (on_points A F R x).toMul = x.toMul ≫ morph A F := by
  apply (group B).evalOver (Sp.pt (algebraMap k R)) |>.injective
  exact (AGp.evalOver_asOver (s := Sp.pt (algebraMap k R)) F x.toMul).symm

theorem isMonHom {B : SAV.AbVar k} (F : group A ⟶ group B) : IsMonHom (morph A F) := by
  rw [← groupLaw A, ← groupLaw B]
  exact inferInstanceAs (IsMonHom F.asOver)

/-- The actual action of geometric endomorphisms on the ShaAV point group. -/
def action (A : SAV.AbVar k) (R : Type) [CommRing R] [Algebra k R] :
    CategoryTheory.End (group A) →+* AddMonoid.End (A.Point R) where
  toFun F := on_points A F R
  map_zero' := by ext x; rfl
  map_one' := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

end MRScout.Abelian
#print axioms MRScout.Abelian.group
#print axioms MRScout.Abelian.groupLaw
#print axioms MRScout.Abelian.abVar
#print axioms MRScout.Abelian.compare
#print axioms MRScout.Abelian.natural
#print axioms MRScout.Abelian.on_points_natural
#print axioms MRScout.Abelian.map_morph
#print axioms MRScout.Abelian.isMonHom
#print axioms MRScout.Abelian.action
