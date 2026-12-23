-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import MRField.Release.MRGeometry.Xu.DivisionH1
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Level.BaseChange

/-! # Galois transport of the division-character comparison -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison

namespace MumfordTateAbelian.DivisionTorsor

noncomputable section

variable {k : Type} [Field k] {S : Scheme.{0}} {g : ℕ}
variable (A : AbelianScheme g S) (b : Sp k ⟶ S)
variable (u : Sp k ≅ Sp k) (hu : u.hom ≫ b = b)

private abbrev fiber := A.pullback b
private abbrev projection : (fiber A b).scheme.left ⟶ A.scheme.left := pullback.fst A.scheme.hom b

/-- The morphism on the geometric fiber induced by an automorphism of its base. -/
def baseAutomorphismMap : (fiber A b).scheme.left ⟶ (fiber A b).scheme.left :=
  pullback.lift (projection A b) ((fiber A b).scheme.hom ≫ u.hom) (by
    change pullback.fst A.scheme.hom b ≫ A.scheme.hom =
      (pullback.snd A.scheme.hom b ≫ u.hom) ≫ b
    rw [Category.assoc, hu, pullback.condition])

@[reassoc (attr := simp)] theorem baseAutomorphismMap_fst :
    baseAutomorphismMap A b u hu ≫ projection A b = projection A b :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] theorem baseAutomorphismMap_snd :
    baseAutomorphismMap A b u hu ≫ (fiber A b).scheme.hom = (fiber A b).scheme.hom ≫ u.hom :=
  pullback.lift_snd ..

private abbrev changedTest (T : Over (Sp k)) := Over.mk (T.hom ≫ u.hom)

private def changedTestToOriginal (T : Over (Sp k)) :
    (Over.map b).obj (changedTest u T) ⟶ (Over.map b).obj T :=
  Over.homMk (𝟙 T.left) (by
    change 𝟙 T.left ≫ (T.hom ≫ b) = (T.hom ≫ u.hom) ≫ b
    rw [Category.id_comp, Category.assoc, hu])

private def transportPoints (T : Over (Sp k)) :
    (fiber A b).Points T →* (fiber A b).Points (changedTest u T) :=
  (A.baseChangePointsMulEquiv b (changedTest u T)).symm.toMonoidHom.comp
    ((A.pointsPullback (changedTestToOriginal b u hu T)).comp
      (A.baseChangePointsMulEquiv b T).toMonoidHom)

private lemma transportPoints_left (T : Over (Sp k)) (x : (fiber A b).Points T) :
    (transportPoints A b u hu T x).left = x.left ≫ baseAutomorphismMap A b u hu := by
  apply pullback.hom_ext
  · have e := (A.baseChangePointsMulEquiv b (changedTest u T)).apply_symm_apply
      (A.pointsPullback (changedTestToOriginal b u hu T) (A.baseChangePointsMulEquiv b T x))
    change A.baseChangePointsMulEquiv b (changedTest u T) (transportPoints A b u hu T x) = _ at e
    have h := congrArg Over.Hom.left e
    change (transportPoints A b u hu T x).left ≫ projection A b =
      𝟙 T.left ≫ (x.left ≫ projection A b) at h
    change (transportPoints A b u hu T x).left ≫ projection A b =
      (x.left ≫ baseAutomorphismMap A b u hu) ≫ projection A b
    rw [h, Category.id_comp, Category.assoc, baseAutomorphismMap_fst]
  · change (transportPoints A b u hu T x).left ≫ (fiber A b).scheme.hom =
      (x.left ≫ baseAutomorphismMap A b u hu) ≫ (fiber A b).scheme.hom
    rw [Over.w, Category.assoc, baseAutomorphismMap_snd, ← Category.assoc, Over.w]
    rfl

private lemma transportPoints_pow (T : Over (Sp k)) (x : (fiber A b).Points T) (N : ℕ) :
    (x ^ N).left ≫ baseAutomorphismMap A b u hu = (transportPoints A b u hu T x ^ N).left := by
  rw [← transportPoints_left, map_pow]


/-- Multiplication on the geometric fiber commutes with the base automorphism. -/
theorem baseAutomorphismMap_division (N : ℕ) :
    CommSq (baseAutomorphismMap A b u hu) (divisionMap (fiber A b) N)
      (divisionMap (fiber A b) N) (baseAutomorphismMap A b u hu) := by
  constructor
  let B := fiber A b
  let a := baseAutomorphismMap A b u hu
  let x := transportPoints A b u hu B.scheme (𝟙 B.scheme)
  have hx : x.left = a := by rw [transportPoints_left, Over.id_left, Category.id_comp]
  have h := transportPoints_pow A b u hu B.scheme (𝟙 B.scheme) N
  have h' := (MonObj.comp_pow (𝟙 B.scheme : B.scheme ⟶ B.scheme) N x)
  rw [Category.comp_id] at h'
  change a ≫ divisionMap B N = divisionMap B N ≫ a
  rw [h, ← congrArg Over.Hom.left h', Over.comp_left, hx]

private def rationalTestMap :
    Over.mk (𝟙 (Sp k)) ⟶ changedTest u (Over.mk (𝟙 (Sp k))) :=
  Over.homMk u.inv (by
    change u.inv ≫ (𝟙 (Sp k) ≫ u.hom) = 𝟙 (Sp k)
    rw [Category.id_comp, u.inv_hom_id])

/-- Transport on rational points of the geometric fiber, with the inverse
base automorphism acting on the source of each point. -/
def baseAutomorphismPoints :
    (fiber A b).Points (Over.mk (𝟙 (Sp k))) →* (fiber A b).Points (Over.mk (𝟙 (Sp k))) :=
  ((fiber A b).pointsPullback (rationalTestMap u)).comp (transportPoints A b u hu (Over.mk (𝟙 (Sp k))))

@[reassoc] theorem baseAutomorphismPoints_left (x : (fiber A b).Points (Over.mk (𝟙 (Sp k)))) :
    (baseAutomorphismPoints A b u hu x).left = u.inv ≫ x.left ≫ baseAutomorphismMap A b u hu := by
  change u.inv ≫ (transportPoints A b u hu (Over.mk (𝟙 (Sp k))) x).left = _
  rw [transportPoints_left]

private def geometricTestIso : Over.mk b ≅ (Over.map b).obj (Over.mk (𝟙 (Sp k))) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (𝟙 _ ≫ b) = b
    simp only [Category.id_comp])

/-- The rational points of a fiber agree with the points of the original
scheme over the corresponding test scheme. -/
def geometricPointsEquiv : (fiber A b).Points (Over.mk (𝟙 (Sp k))) ≃* A.Points (Over.mk b) :=
  (A.baseChangePointsMulEquiv b _).trans
    { toFun := A.pointsPullback (geometricTestIso b).hom
      invFun := A.pointsPullback (geometricTestIso b).inv
      map_mul' := (A.pointsPullback (geometricTestIso b).hom).map_mul
      left_inv := fun _ => by simp only [AbelianScheme.pointsPullback_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      right_inv := fun _ => by simp only [AbelianScheme.pointsPullback_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp] }

@[simp] theorem geometricPointsEquiv_left (x : (fiber A b).Points (Over.mk (𝟙 (Sp k)))) :
    (geometricPointsEquiv A b x).left = x.left ≫ projection A b := by
  change 𝟙 _ ≫ (x.left ≫ projection A b) = _
  rw [Category.id_comp]

/-- The inverse base automorphism, viewed as an endomorphism of the test scheme. -/
def inverseTestAutomorphism : Over.mk b ⟶ Over.mk b :=
  Over.homMk u.inv (by
    change u.inv ≫ b = b
    calc
      _ = u.inv ≫ (u.hom ≫ b) := congrArg (u.inv ≫ ·) hu.symm
      _ = b := u.inv_hom_id_assoc b)

/-- On points of the original scheme, transport on the fiber is precomposition
with the inverse base automorphism. -/
theorem geometricPointsEquiv_baseAutomorphism (x : (fiber A b).Points (Over.mk (𝟙 (Sp k)))) :
    geometricPointsEquiv A b (baseAutomorphismPoints A b u hu x) =
      A.pointsPullback (inverseTestAutomorphism b u hu) (geometricPointsEquiv A b x) := by
  apply Over.OverMorphism.ext
  change (geometricPointsEquiv A b (baseAutomorphismPoints A b u hu x)).left =
    u.inv ≫ (geometricPointsEquiv A b x).left
  rw [geometricPointsEquiv_left, geometricPointsEquiv_left, baseAutomorphismPoints_left]
  simp only [Category.assoc, baseAutomorphismMap_fst]

variable [CharZero k] [IsAlgClosed k] (q : ℕ) [Fact q.Prime] (m : ℕ) [NeZero (q ^ m)]

/-- The induced transport on division points. -/
def baseAutomorphismTorsion :
    rationalTorsion (fiber A b) q m →ₗ[ZMod (q ^ m)] rationalTorsion (fiber A b) q m :=
  ((Add.Tate.mapLevel q (baseAutomorphismPoints A b u hu).toAdditive m).toAddMonoidHom).toZModLinearMap (q ^ m)

private def divisionCoverTransport :
    Sh.Piece (EtSite.map (baseAutomorphismMap A b u hu))
      (divisionCover (fiber A b) (q ^ m)) (divisionCover (fiber A b) (q ^ m)) :=
  Sh.Piece.chart (OverSite.square EtField.sp (baseAutomorphismMap_division A b u hu (q ^ m)))

private def transportTestMap (p : (fiber A b).scheme.left.GeomPt) :
    Over.mk ((p.push (baseAutomorphismMap A b u hu)).hom ≫ (fiber A b).scheme.hom) ⟶
      changedTest u (Over.mk (p.hom ≫ (fiber A b).scheme.hom)) :=
  Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ ((p.hom ≫ (fiber A b).scheme.hom) ≫ u.hom) =
      (p.hom ≫ baseAutomorphismMap A b u hu) ≫ (fiber A b).scheme.hom
    simp only [Category.id_comp, Category.assoc, baseAutomorphismMap_snd])

private def transportGeometricPoints (p : (fiber A b).scheme.left.GeomPt) :
    (fiber A b).Points (Over.mk (p.hom ≫ (fiber A b).scheme.hom)) →*
      (fiber A b).Points (Over.mk ((p.push (baseAutomorphismMap A b u hu)).hom ≫ (fiber A b).scheme.hom)) :=
  ((fiber A b).pointsPullback (transportTestMap A b u hu p)).comp (transportPoints A b u hu _)

omit [CharZero k] [IsAlgClosed k] in
private lemma transportGeometricPoints_left (p : (fiber A b).scheme.left.GeomPt)
    (x : (fiber A b).Points (Over.mk (p.hom ≫ (fiber A b).scheme.hom))) :
    (transportGeometricPoints A b u hu p x).left = x.left ≫ baseAutomorphismMap A b u hu := by
  change 𝟙 _ ≫ (transportPoints A b u hu _ x).left = _
  rw [Category.id_comp, transportPoints_left]

omit [IsAlgClosed k] [Fact q.Prime] in
private lemma liftPoint_transport (p : (fiber A b).scheme.left.GeomPt)
    (x : divisionCover (fiber A b) (q ^ m) p) :
    liftPoint (fiber A b) (q ^ m) (p.push (baseAutomorphismMap A b u hu))
        ((divisionCoverTransport A b u hu q m).app p x) =
      transportGeometricPoints A b u hu p (liftPoint (fiber A b) (q ^ m) p x) := by
  apply Over.OverMorphism.ext
  exact (transportGeometricPoints_left A b u hu p (liftPoint (fiber A b) (q ^ m) p x)).symm

omit [CharZero k] [IsAlgClosed k] in
private lemma transportPoints_fieldExtension (p : (fiber A b).scheme.left.GeomPt)
    (x : (fiber A b).Points (Over.mk (𝟙 (Sp k)))) :
    let r := p.hom ≫ (fiber A b).scheme.hom
    let r' := (p.push (baseAutomorphismMap A b u hu)).hom ≫ (fiber A b).scheme.hom
    transportGeometricPoints A b u hu p (FieldExtensionPoints.fieldPointMap r (fiber A b).scheme x) =
      FieldExtensionPoints.fieldPointMap r' (fiber A b).scheme (baseAutomorphismPoints A b u hu x) := by
  dsimp only
  apply Over.OverMorphism.ext
  rw [transportGeometricPoints_left]
  change ((p.hom ≫ (fiber A b).scheme.hom) ≫ x.left) ≫ baseAutomorphismMap A b u hu =
    ((p.hom ≫ baseAutomorphismMap A b u hu) ≫ (fiber A b).scheme.hom) ≫
      (baseAutomorphismPoints A b u hu x).left
  rw [baseAutomorphismPoints_left]
  simp only [Category.assoc, baseAutomorphismMap_snd_assoc, u.hom_inv_id_assoc]

private lemma divisionDifference_transport (p : (fiber A b).scheme.left.GeomPt)
    (x y : divisionCover (fiber A b) (q ^ m) p) :
    divisionDifference (fiber A b) q m (p.push (baseAutomorphismMap A b u hu))
        ((divisionCoverTransport A b u hu q m).app p x)
        ((divisionCoverTransport A b u hu q m).app p y) =
      baseAutomorphismTorsion A b u hu q m (divisionDifference (fiber A b) q m p x y) := by
  let B := fiber A b
  let p' := p.push (baseAutomorphismMap A b u hu)
  let e := fieldPowerTorsionEquiv B q m (p.hom ≫ B.scheme.hom)
  let e' := fieldPowerTorsionEquiv B q m (p'.hom ≫ B.scheme.hom)
  let t := divisionDifference B q m p x y
  let v := transportGeometricPoints A b u hu p
  let f := Add.Tate.mapLevel q v.toAdditive m
  have h (z : rationalTorsion B q m) : e' (baseAutomorphismTorsion A b u hu q m z) = f (e z) := by
    apply Subtype.ext
    apply Additive.toMul.injective
    exact (transportPoints_fieldExtension A b u hu p z.val.toMul).symm
  apply e'.injective
  change e' (e'.symm _) = e' (baseAutomorphismTorsion A b u hu q m t)
  rw [e'.apply_symm_apply, h]
  change _ = f (e (e.symm _))
  rw [e.apply_symm_apply]
  apply Subtype.ext
  apply Additive.toMul.injective
  change liftPoint B (q ^ m) p' ((divisionCoverTransport A b u hu q m).app p y) /
      liftPoint B (q ^ m) p' ((divisionCoverTransport A b u hu q m).app p x) =
    v (liftPoint B (q ^ m) p y / liftPoint B (q ^ m) p x)
  rw [liftPoint_transport, liftPoint_transport, map_div]

variable (s : k →+* ℂ) [ArtinKit]

set_option maxHeartbeats 1000000 in
/-- Pullback along a base automorphism acts on division characters by
precomposition with the induced transport of their torsion points. -/
theorem divisionTorsorH1_baseAutomorphism
    (χ : rationalTorsion (fiber A b) q m →ₗ[ZMod (q ^ m)] ZMod (q ^ m)) :
    (Et.pull (ZMod (q ^ m)) (baseAutomorphismMap A b u hu)).H 1
      (divisionTorsorH1 (fiber A b) q m s χ) =
    divisionTorsorH1 (fiber A b) q m s (χ.comp (baseAutomorphismTorsion A b u hu q m)) := by
  let B := fiber A b
  let X := B.scheme.left
  let R := ZMod (q ^ m)
  let a := baseAutomorphismMap A b u hu
  let f := EtSite.map a
  let U := Sh.const (EtSite X) Unit
  let j := Sh.Piece.unit f U
  let l := divisionCoverTransport A b u hu q m
  let T := constantDivisionTorsor B q m
  let surj := divisionProjection_surjective B (q ^ m)
  let ψ := χ.comp (baseAutomorphismTorsion A b u hu q m)
  let z := T.classOfCharacter surj χ.toAddMonoidHom
  let w := T.classOfCharacter surj ψ.toAddMonoidHom
  have h : (AbSh.Arrow.const f (AddMonoidHom.id R)).H 1 z = w :=
    T.classOfCharacter_pull T f (AddMonoidHom.id R) j l (fun _ _ => rfl) surj surj
      χ.toAddMonoidHom ψ.toAddMonoidHom (fun p x => by
        change χ (divisionDifference B q m (p.push a) (l.app p (x.val 0)) (l.app p (x.val 1))) =
          χ (baseAutomorphismTorsion A b u hu q m (divisionDifference B q m p (x.val 0) (x.val 1)))
        exact congrArg χ (divisionDifference_transport A b u hu q m p (x.val 0) (x.val 1)))
  have e := etaleAbEquiv_natural R a (AddMonoidHom.id R) 1 z
  rw [Et.post_id, Cx.Hom.id_H, AddMonoidHom.id_apply, h] at e
  simpa only [divisionTorsorH1_apply] using e.symm

end
end MumfordTateAbelian.DivisionTorsor
