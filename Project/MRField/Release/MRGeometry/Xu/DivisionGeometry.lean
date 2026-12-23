-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import MRField.Release.MRGeometry.Xu.EtaleConstantSections
import MRField.Release.MRGeometry.Xu.FiniteEtaleLabels
import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.FieldExtension
import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.GeometricDivision
import OAI.NumberTheory.Transcendence.Deep.Et.Site
import OAI.NumberTheory.Transcendence.Geo.Topos.CechNerve

/-! # The finite étale division cover -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison

namespace MumfordTateAbelian.DivisionTorsor

noncomputable section

variable {k : Type} [Field k] [CharZero k] {g : ℕ} (A : AbelianScheme g (Sp k))

/-- The morphism given by multiplication by the displayed integer. -/
abbrev divisionMap (N : ℕ) : A.scheme.left ⟶ A.scheme.left :=
  ((𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ N).left

private instance divisionMapEtale (N : ℕ) [NeZero N] : Etale (divisionMap A N) :=
  (GeometricDivision.multiplication_finite_etale A N).2

/-- The étale chart given by multiplication. -/
abbrev divisionChart (N : ℕ) [NeZero N] : A.scheme.left.EtChart :=
  Scheme.EtChart.of (divisionMap A N)

/-- The multiplication cover regarded as a representable sheaf on the small étale site. -/
@[implicit_reducible]
def divisionCover (N : ℕ) [NeZero N] : Sh (EtSite A.scheme.left) :=
  (EtSite A.scheme.left).yon (divisionChart A N)

/-- Projection from the multiplication cover to the terminal sheaf. -/
def divisionProjection (N : ℕ) [NeZero N] :
    (divisionCover A N).Hom (Sh.const (EtSite A.scheme.left) Unit) where
  app _ _ := ()
  map _ _ _ := Sheets.global_const _ () _

lemma divisionProjection_surjective (N : ℕ) [NeZero N] (p : A.scheme.left.GeomPt) :
    Function.Surjective (divisionProjection A N p) := by
  have h := GeometricDivision.multiplication_surjective A N
  obtain ⟨x, hx⟩ := h.surj p.center
  obtain ⟨u, _⟩ := p.exists_lift_of_center (divisionMap A N) x hx
  intro y
  change Unit at y
  cases y
  exact ⟨u, rfl⟩

private abbrev test (p : A.scheme.left.GeomPt) : Over (Sp k) :=
  Over.mk (p.hom ≫ A.scheme.hom)

/-- A geometric lift to the division cover, viewed as a point of the abelian variety. -/
def liftPoint (N : ℕ) (p : A.scheme.left.GeomPt) (t : p.Lift (divisionMap A N)) :
    A.Points (test A p) :=
  Over.homMk t.hom (by
    change t.hom ≫ A.scheme.hom = p.hom ≫ A.scheme.hom
    rw [← t.fac, Category.assoc, Over.w])

omit [CharZero k] in
lemma liftPoint_pow (N : ℕ) (p : A.scheme.left.GeomPt) (t : p.Lift (divisionMap A N)) :
    liftPoint A N p t ^ N = Over.homMk p.hom rfl := by
  apply Over.OverMorphism.ext
  have he := (MonObj.comp_pow (𝟙 A.scheme : A.scheme ⟶ A.scheme) N (liftPoint A N p t)).symm
  rw [Category.comp_id] at he
  exact (congrArg (fun z : test A p ⟶ A.scheme => z.left) he).trans t.fac

variable (q : ℕ) [Fact q.Prime] (m : ℕ)

/-- The difference between two lifts in a geometric fiber is torsion. -/
def geometricDifference (p : A.scheme.left.GeomPt) (u v : p.Lift (divisionMap A (q ^ m))) :
    Add.Tate.torsion q (Additive (A.Points (test A p))) m :=
  ⟨Additive.ofMul (liftPoint A (q ^ m) p v / liftPoint A (q ^ m) p u), by
    change Additive.ofMul ((liftPoint A (q ^ m) p v / liftPoint A (q ^ m) p u) ^ (q ^ m)) = 0
    rw [div_pow, liftPoint_pow, liftPoint_pow, div_self']
    rfl⟩

variable [IsAlgClosed k]

/-- Extension between algebraically closed fields identifies their torsion points. -/
def fieldPowerTorsionEquiv {Ω : Type} [Field Ω] (b : Sp Ω ⟶ Sp k) :
    Add.Tate.torsion q (Additive (A.Points (Over.mk (𝟙 (Sp k))))) m ≃ₗ[ℤ_[q]]
      Add.Tate.torsion q (Additive (A.Points (Over.mk b))) m := by
  letI : NeZero (q ^ m) := ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩
  have he := OAI.AlgebraicGeometry.AbelianScheme.TorsionQuotient.Etale.TorsionEtale.torsion_finite_etale
    A.scheme (q ^ m)
    (GeometricDivision.field_integer_unit_at_stalk (q ^ m) (k := k))
  letI := he.1
  letI := he.2
  exact LinearEquiv.ofBijective (Add.Tate.mapLevel q (FieldExtension.fieldPointAddMap b A.scheme) m)
    ⟨FieldExtension.fieldTorsionMap_injective b A.scheme q m,
      FieldExtension.finiteEtale_fieldTorsionMap_surjective b A.scheme q m⟩

/-- The difference between two lifts with its unique label over the base field. -/
def divisionDifference (p : A.scheme.left.GeomPt) (u v : p.Lift (divisionMap A (q ^ m))) :
    Add.Tate.torsion q (Additive (A.Points (Over.mk (𝟙 (Sp k))))) m :=
  (fieldPowerTorsionEquiv A q m (p.hom ≫ A.scheme.hom)).symm (geometricDifference A q m p u v)

variable [NeZero (q ^ m)]

/-- The torsion points of the chosen level over the base field. -/
abbrev rationalTorsion := Add.Tate.torsion q (Additive (A.Points (Over.mk (𝟙 (Sp k))))) m

private def structurePoint (W : Over (Sp k)) : W ⟶ Over.mk (𝟙 (Sp k)) :=
  Over.homMk W.hom (Category.comp_id _)

private def translateBy (t : rationalTorsion A q m) : A.scheme ⟶ A.scheme :=
  (𝟙 A.scheme) * (structurePoint A.scheme ≫ t.val.toMul)

omit [CharZero k] [Fact q.Prime] [IsAlgClosed k] [NeZero (q ^ m)] in
private lemma translateBy_over (t : rationalTorsion A q m) :
    translateBy A q m t ≫ ((𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ (q ^ m)) =
      (𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ (q ^ m) := by
  have ht : t.val.toMul ^ (q ^ m) = 1 := congrArg Additive.toMul t.property
  rw [MonObj.comp_pow, Category.comp_id, translateBy, mul_pow, ← MonObj.comp_pow, ht,
    MonObj.comp_one, mul_one]

private def translationChart (t : rationalTorsion A q m) :
    divisionChart A (q ^ m) ⟶ divisionChart A (q ^ m) :=
  ⟨(translateBy A q m t).left, congrArg Over.Hom.left (translateBy_over A q m t)⟩

/-- Translation on the source by torsion gives a deck transformation of the cover. -/
def divisionTranslation (t : rationalTorsion A q m) :
    (divisionCover A (q ^ m)).Hom (divisionCover A (q ^ m)) :=
  (EtSite A.scheme.left).yonMap (translationChart A q m t)

omit [CharZero k] [IsAlgClosed k] in
private lemma liftPoint_injective (N : ℕ) (p : A.scheme.left.GeomPt) :
    Function.Injective (liftPoint A N p) := by
  intro x y he
  exact OverPoint.Lift.ext (congrArg Over.Hom.left he)

omit [NeZero (q ^ m)] in
private lemma fieldPowerTorsionEquiv_point {Ω : Type} [Field Ω] (b : Sp Ω ⟶ Sp k)
    (t : rationalTorsion A q m) :
    (fieldPowerTorsionEquiv A q m b t).val.toMul = structurePoint (Over.mk b) ≫ t.val.toMul := rfl

lemma liftPoint_translation (t : rationalTorsion A q m) (p : A.scheme.left.GeomPt)
    (x : p.Lift (divisionMap A (q ^ m))) :
    liftPoint A (q ^ m) p (divisionTranslation A q m t p x) =
      liftPoint A (q ^ m) p x * (fieldPowerTorsionEquiv A q m (p.hom ≫ A.scheme.hom) t).val.toMul := by
  have h : liftPoint A (q ^ m) p x ≫ structurePoint A.scheme = structurePoint (test A p) := by
    apply Over.OverMorphism.ext
    exact Over.w _
  have he : liftPoint A (q ^ m) p (divisionTranslation A q m t p x) =
      liftPoint A (q ^ m) p x ≫ translateBy A q m t := rfl
  rw [he, translateBy, MonObj.comp_mul, Category.comp_id, ← Category.assoc, h,
    fieldPowerTorsionEquiv_point]

lemma divisionTranslation_add (s t : rationalTorsion A q m) (p : A.scheme.left.GeomPt)
    (x : p.Lift (divisionMap A (q ^ m))) :
    divisionTranslation A q m (s + t) p x =
      divisionTranslation A q m t p (divisionTranslation A q m s p x) := by
  apply liftPoint_injective A (q ^ m) p
  let e := fieldPowerTorsionEquiv A q m (p.hom ≫ A.scheme.hom)
  calc
    _ = liftPoint A (q ^ m) p x * (e (s + t)).val.toMul :=
      liftPoint_translation A q m (s + t) p x
    _ = (liftPoint A (q ^ m) p x * (e s).val.toMul) * (e t).val.toMul := by
      rw [map_add]
      exact (mul_assoc _ _ _).symm
    _ = liftPoint A (q ^ m) p (divisionTranslation A q m s p x) * (e t).val.toMul :=
      congrArg (fun y => y * (e t).val.toMul) (liftPoint_translation A q m s p x).symm
    _ = _ := (liftPoint_translation A q m t p (divisionTranslation A q m s p x)).symm

lemma divisionDifference_translation (t : rationalTorsion A q m) (p : A.scheme.left.GeomPt)
    (x : p.Lift (divisionMap A (q ^ m))) :
    divisionDifference A q m p x (divisionTranslation A q m t p x) = t := by
  let e := fieldPowerTorsionEquiv A q m (p.hom ≫ A.scheme.hom)
  apply e.injective
  change e (e.symm _) = e t
  rw [e.apply_symm_apply]
  apply Subtype.ext
  apply Additive.toMul.injective
  change liftPoint A (q ^ m) p (divisionTranslation A q m t p x) /
    liftPoint A (q ^ m) p x = (e t).val.toMul
  rw [liftPoint_translation, mul_comm, mul_div_cancel_right]

lemma divisionTranslation_difference (p : A.scheme.left.GeomPt)
    (x y : p.Lift (divisionMap A (q ^ m))) :
    divisionTranslation A q m (divisionDifference A q m p x y) p x = y := by
  apply liftPoint_injective A (q ^ m) p
  let e := fieldPowerTorsionEquiv A q m (p.hom ≫ A.scheme.hom)
  rw [liftPoint_translation]
  change liftPoint A (q ^ m) p x * (e (e.symm _)).val.toMul = liftPoint A (q ^ m) p y
  rw [e.apply_symm_apply]
  change liftPoint A (q ^ m) p x * (liftPoint A (q ^ m) p y / liftPoint A (q ^ m) p x) = _
  rw [mul_comm, div_mul_cancel]

open OAI.AlgebraicGeometry.AbelianScheme.TorsionQuotient

private abbrev torsionScheme := SubgroupFunctor.torsionScheme A.scheme (q ^ m)

private def rationalTorsionOf (t : Over.mk (𝟙 (Sp k)) ⟶ torsionScheme A q m) :
    rationalTorsion A q m :=
  ⟨Additive.ofMul (t ≫ SubgroupFunctor.torsionι A.scheme (q ^ m)),
    congrArg Additive.ofMul ((SubgroupFunctor.factors_through_torsion_iff (q ^ m) _).mp ⟨t, rfl⟩)⟩

private def torsionLabelModel : ConstantGroupModel (torsionScheme A q m) := by
  have he := Etale.TorsionEtale.torsion_finite_etale A.scheme (q ^ m)
    (GeometricDivision.field_integer_unit_at_stalk (q ^ m) (k := k))
  letI : IsFinite (torsionScheme A q m).hom := he.1
  letI : AlgebraicGeometry.Etale (torsionScheme A q m).hom := he.2
  exact finiteEtaleConstantGroupModel _

private abbrev chartOver (W : A.scheme.left.EtChart) : Over (Sp k) :=
  Over.mk (W.hom ≫ A.scheme.hom)

private def chartLiftOver (W : A.scheme.left.EtChart) (p : A.scheme.left.GeomPt) (y : p.Lift W.hom) :
    test A p ⟶ chartOver A W :=
  Over.homMk y.hom (by simp [chartOver, test, ← Category.assoc])

private def chartMap (W : A.scheme.left.EtChart) (f : W ⟶ divisionChart A (q ^ m)) :
    chartOver A W ⟶ A.scheme :=
  Over.homMk f.left (by
    change f.left ≫ A.scheme.hom = W.hom ≫ A.scheme.hom
    rw [← f.w, Category.assoc]
    exact congrArg (fun z => f.left ≫ z) (Over.w ((𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ (q ^ m))).symm)

omit [Fact q.Prime] [IsAlgClosed k] in
private lemma chartMap_pow (W : A.scheme.left.EtChart) (f : W ⟶ divisionChart A (q ^ m)) :
    (chartMap A q m W f) ^ (q ^ m) = Over.homMk W.hom rfl := by
  apply Over.OverMorphism.ext
  have he := (MonObj.comp_pow (𝟙 A.scheme : A.scheme ⟶ A.scheme) (q ^ m) (chartMap A q m W f)).symm
  rw [Category.comp_id] at he
  exact (congrArg Over.Hom.left he).trans f.w

private def chartDifference (W : A.scheme.left.EtChart) (f g : W ⟶ divisionChart A (q ^ m)) :
    chartOver A W ⟶ torsionScheme A q m :=
  SubgroupFunctor.torsionLift (q ^ m) (chartMap A q m W g / chartMap A q m W f)
    (by rw [div_pow, chartMap_pow, chartMap_pow, div_self'])

private def chartLabel (W : A.scheme.left.EtChart) (f g : W ⟶ divisionChart A (q ^ m)) :
    LocallyConstant W.left (rationalTorsion A q m) :=
  ((torsionLabelModel A q m).label (chartDifference A q m W f g)).map (rationalTorsionOf A q m)

private lemma chartLabel_eq (W : A.scheme.left.EtChart) (f g : W ⟶ divisionChart A (q ^ m))
    (p : A.scheme.left.GeomPt) (y : p.Lift W.hom) :
    chartLabel A q m W f g (y.hom (default : Sp p.Ω)) =
      divisionDifference A q m p (OverPoint.Lift.res y f) (OverPoint.Lift.res y g) := by
  let e := fieldPowerTorsionEquiv A q m (p.hom ≫ A.scheme.hom)
  apply e.injective
  change e _ = e (e.symm _)
  rw [e.apply_symm_apply]
  apply Subtype.ext
  apply Additive.toMul.injective
  change (e (chartLabel A q m W f g (y.hom (default : Sp p.Ω)))).val.toMul =
    liftPoint A (q ^ m) p (OverPoint.Lift.res y g) / liftPoint A (q ^ m) p (OverPoint.Lift.res y f)
  have he := (torsionLabelModel A q m).label_pull (chartDifference A q m W f g)
    (p.hom ≫ A.scheme.hom) (chartLiftOver A W p y)
  change FieldExtensionPoints.fieldTestMap (p.hom ≫ A.scheme.hom) ≫
    (torsionLabelModel A q m).label (chartDifference A q m W f g) (y.hom (default : Sp p.Ω)) =
    chartLiftOver A W p y ≫ chartDifference A q m W f g at he
  rw [fieldPowerTorsionEquiv_point]
  change _ ≫ (_ ≫ SubgroupFunctor.torsionι A.scheme (q ^ m)) = _
  rw [← Category.assoc]
  change (FieldExtensionPoints.fieldTestMap (p.hom ≫ A.scheme.hom) ≫ _) ≫ _ = _
  rw [he, Category.assoc]
  change chartLiftOver A W p y ≫ (chartDifference A q m W f g ≫ _) = _
  rw [chartDifference, SubgroupFunctor.torsionLift_ι, GrpObj.comp_div]
  rfl

/-- The difference of two division lifts is locally constant on their overlap. -/
def divisionDifferenceMorphism :
    (Sh.cech (divisionProjection A (q ^ m)) 1).Hom (Sh.const _ (rationalTorsion A q m)) where
  app p y := divisionDifference A q m p (y.val 0) (y.val 1)
  map W s hs := by
    let S := EtSite A.scheme.left
    apply (Sheets.const S (rationalTorsion A q m)).locality
    intro p y
    have h₀ : (S.chart (divisionChart A (q ^ m))).Good (fun r z => (s r z).val 0) :=
      hs 0
    have h₁ : (S.chart (divisionChart A (q ^ m))).Good (fun r z => (s r z).val 1) :=
      hs 1
    obtain ⟨W₀, y₀, i, hi, f, hf⟩ := h₀ p y
    obtain ⟨W₁, y₁, j, hj, g, hg⟩ := (h₁.res i) p y₀
    refine ⟨W₁, y₁, j ≫ i, by rw [S.map_comp, hj, hi], ?_⟩
    exact (ConstantSections.ofLocallyConstant W₁ (chartLabel A q m W₁ (j ≫ f) g)).map.good.congr
      (fun r z => by
        have e₀ := congrFun (congrFun hf r) (S.map j r z)
        have e₁ : S.map g r z = (s r (S.map i r (S.map j r z))).val 1 := congrFun (congrFun hg r) z
        rw [← S.map_comp, ← S.map_comp] at e₀
        rw [← S.map_comp] at e₁
        rw [show (ConstantSections.ofLocallyConstant W₁ (chartLabel A q m W₁ (j ≫ f) g)) r z =
          chartLabel A q m W₁ (j ≫ f) g (z.hom (default : Sp r.Ω)) from rfl, chartLabel_eq]
        exact congrArg₂ (divisionDifference A q m r) e₀ e₁)

/-- Multiplication by `q` refines the lower division cover by the next level. -/
def divisionRefinement [NeZero (q ^ (m + 1))] :
    (divisionCover A (q ^ (m + 1))).Hom (divisionCover A (q ^ m)) :=
  (EtSite A.scheme.left).yonMap (show divisionChart A (q ^ (m + 1)) ⟶ divisionChart A (q ^ m) from
    ⟨divisionMap A q, by
      change ((((𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ q) ≫
        ((𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ (q ^ m))).left) = divisionMap A (q ^ (m + 1))
      rw [MonObj.comp_pow, Category.comp_id, ← pow_mul, ← pow_succ']⟩)

/-- Differences of refined lifts are the images of their differences under the
transition on the Tate tower. -/
theorem divisionDifference_refinement [NeZero (q ^ (m + 1))] (p : A.scheme.left.GeomPt)
    (u v : divisionCover A (q ^ (m + 1)) p) :
    divisionDifference A q m p (divisionRefinement A q m p u) (divisionRefinement A q m p v) =
      Add.Tate.transition q m (divisionDifference A q (m + 1) p u v) := by
  let b := p.hom ≫ A.scheme.hom
  let e := fieldPowerTorsionEquiv A q m b
  let e' := fieldPowerTorsionEquiv A q (m + 1) b
  let t := divisionDifference A q (m + 1) p u v
  have hcomm : e (Add.Tate.transition q m t) = Add.Tate.transition q m (e' t) :=
    Add.Tate.mapLevel_transition q (FieldExtension.fieldPointAddMap b A.scheme) m t
  apply e.injective
  rw [hcomm]
  change e (e.symm _) = Add.Tate.transition q m (e' (e'.symm _))
  rw [e.apply_symm_apply, e'.apply_symm_apply]
  apply Subtype.ext
  apply Additive.toMul.injective
  change (liftPoint A (q ^ m) p (divisionRefinement A q m p v) /
      liftPoint A (q ^ m) p (divisionRefinement A q m p u)) =
    (liftPoint A (q ^ (m + 1)) p v / liftPoint A (q ^ (m + 1)) p u) ^ q
  have hl (x : divisionCover A (q ^ (m + 1)) p) :
      liftPoint A (q ^ m) p (divisionRefinement A q m p x) = liftPoint A (q ^ (m + 1)) p x ^ q := by
    change liftPoint A (q ^ (m + 1)) p x ≫ (𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ q = _
    rw [MonObj.comp_pow, Category.comp_id]
  rw [hl, hl, div_pow]

end
end MumfordTateAbelian.DivisionTorsor
