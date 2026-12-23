-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Geometry.Manifold.ChartedSpace
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
import OAI.NumberTheory.Transcendence.Deep.Artin.BET
import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Betti.DegreeOne

/-! # Multiplication on degree-one cohomology -/

open CategoryTheory AlgebraicGeometry Matrix Module
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes

namespace MumfordTateAbelian.DivisionTorsor

noncomputable section

variable {k : Type} [Field k] {g : ℕ} (A : AbelianScheme g (Sp k))

/-- The separated finite-type scheme underlying the abelian variety. -/
@[implicit_reducible]
def abelianSFT : SchFT k where
  X := A.scheme.left
  π := A.scheme.hom
  sft :=
    { toIsSeparated := inferInstance
      toQuasiCompact := inferInstance
      toLocallyOfFiniteType := inferInstance }

variable (s : k →+* ℂ)

/-- The complex points of the abelian variety at the chosen embedding. -/
abbrev AnalyticPoints := (abelianSFT A).pt (Sp.pt s)

private def overPoint {X : SchFT k} (x : X.pt (Sp.pt s)) :
    Over.mk (Sp.map s) ⟶ Over.mk X.π :=
  Over.homMk x.val.hom (congrArg Scheme.pt.hom x.property)

private def pointEquiv : AnalyticPoints A s ≃ Additive (A.Points (Over.mk (Sp.map s))) where
  toFun x := Additive.ofMul (overPoint s x)
  invFun x := ⟨⟨x.toMul.left⟩, Scheme.pt.ext (Over.w x.toMul)⟩
  left_inv _ := Subtype.ext (Scheme.pt.ext rfl)
  right_inv _ := Additive.toMul.injective (Over.OverMorphism.ext rfl)

scoped instance analyticGroup : AddCommGroup (AnalyticPoints A s) := (pointEquiv A s).addCommGroup

/-- Analytic addition comes from the algebraic group law on complex points. -/
def analyticGroupEquiv : AnalyticPoints A s ≃+ Additive (A.Points (Over.mk (Sp.map s))) where
  __ := pointEquiv A s
  map_add' _ _ := (pointEquiv A s).apply_symm_apply _

private def productToTensor : Over.mk ((abelianSFT A).prod (abelianSFT A)).π ⟶ A.scheme ⊗ A.scheme :=
  lift (Over.homMk (SFT.fst (abelianSFT A) (abelianSFT A)).hom (SFT.fst _ _).over)
    (Over.homMk (SFT.snd (abelianSFT A) (abelianSFT A)).hom (SFT.snd _ _).over)

private def multiplication : (abelianSFT A).prod (abelianSFT A) ⟶ abelianSFT A :=
  ⟨(productToTensor A ≫ μ[A.scheme]).left, Over.w _⟩

private lemma multiplication_pt (x y : AnalyticPoints A s) :
    (multiplication A).pt ((SFT.prodPtHomeo (abelianSFT A) (abelianSFT A) (Sp.pt s)).symm (x, y)) =
      x + y := by
  let e := SFT.prodPtHomeo (abelianSFT A) (abelianSFT A) (Sp.pt s)
  let p := e.symm (x, y)
  have hf : overPoint s p ≫ Over.homMk (SFT.fst (abelianSFT A) (abelianSFT A)).hom
      (SFT.fst _ _).over = (pointEquiv A s x).toMul :=
    Over.OverMorphism.ext (congrArg (fun q : AnalyticPoints A s => q.val.hom) (congrArg Prod.fst (e.apply_symm_apply (x,y))))
  have hg : overPoint s p ≫ Over.homMk (SFT.snd (abelianSFT A) (abelianSFT A)).hom
      (SFT.snd _ _).over = (pointEquiv A s y).toMul :=
    Over.OverMorphism.ext (congrArg (fun q : AnalyticPoints A s => q.val.hom) (congrArg Prod.snd (e.apply_symm_apply (x,y))))
  apply (pointEquiv A s).injective
  apply Additive.toMul.injective
  change (overPoint s p) ≫ (productToTensor A ≫ μ[A.scheme]) = ((analyticGroupEquiv A s (x + y)).toMul)
  rw [← Category.assoc, productToTensor, comp_lift, hf, hg, (analyticGroupEquiv A s).map_add]
  rfl

private def negation : abelianSFT A ⟶ abelianSFT A :=
  ⟨(GrpObj.inv : A.scheme ⟶ A.scheme).left, Over.w _⟩

private lemma negation_pt (x : AnalyticPoints A s) : (negation A).pt x = -x := by
  apply (analyticGroupEquiv A s).injective
  rw [map_neg]
  rfl

scoped instance analyticTopologicalGroup : IsTopologicalAddGroup (AnalyticPoints A s) where
  continuous_add := (((multiplication A).an (Sp.pt s)).continuous.comp
    (SFT.prodPtHomeo (abelianSFT A) (abelianSFT A) (Sp.pt s)).symm.continuous).congr
    fun p => multiplication_pt A s p.1 p.2
  continuous_neg := ((negation A).an (Sp.pt s)).continuous.congr (negation_pt A s)

/-- The complex fiber is path connected. -/
theorem analyticPathConnected : PathConnectedSpace (AnalyticPoints A s) := by
  let : ConnectedSpace (AnalyticPoints A s) := A.scheme.hom.connected_an (Sp.pt s)
  have hd := A.scheme.hom.pureDim_an (n := g) (Sp.pt s)
  choose e he using hd
  let : ChartedSpace (Analytic.Cn g) (AnalyticPoints A s) := {
    atlas := Set.range fun x => (e x).toOpenPartialHomeomorph
    chartAt x := (e x).toOpenPartialHomeomorph
    mem_chart_source x := he x
    chart_mem_atlas x := Set.mem_range_self x }
  let : LocallyPathConnectedSpace (AnalyticPoints A s) :=
    ChartedSpace.locallyPathConnectedSpace (Analytic.Cn g) (AnalyticPoints A s)
  exact PathConnectedSpace.of_locallyPathConnectedSpace

private def multiplicationBy (N : ℕ) : abelianSFT A ⟶ abelianSFT A :=
  ⟨((𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ N).left, Over.w _⟩

private lemma multiplicationBy_an (N : ℕ) :
    (multiplicationBy A N).an (Sp.pt s) = (N : ℤ) • ContinuousMap.id (AnalyticPoints A s) := by
  refine ContinuousMap.ext fun x => ?_
  apply (analyticGroupEquiv A s).injective
  rw [ContinuousMap.zsmul_apply, ContinuousMap.id_apply, map_zsmul]
  apply Additive.toMul.injective
  change (pointEquiv A s x).toMul ≫ ((𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ N) =
    (pointEquiv A s x).toMul ^ (N : ℤ)
  rw [zpow_natCast, MonObj.comp_pow, Category.comp_id]

/-- The scheme multiplication morphism acts on complex points by repeated addition. -/
theorem analyticMultiplicationBy_apply (N : ℕ) (x : AnalyticPoints A s) :
    ((𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ N).left.an (s := Sp.pt s)
      (Over.w ((𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ N)) x = N • x := by
  have h := DFunLike.congr_fun (multiplicationBy_an A s N) x
  rwa [ContinuousMap.zsmul_apply, ContinuousMap.id_apply, natCast_zsmul] at h

include s in
/-- Multiplication by `N` acts by zero on degree-one étale cohomology with
constant `ℤ/N` coefficients. -/
theorem division_pull_etale_zero [IsAlgClosed k] [ArtinKit] (N : ℕ) [NeZero N]
    (z : Et.cohom (ZMod N) A.scheme.left 1) :
    (Et.pull (ZMod N) ((𝟙 A.scheme : A.scheme ⟶ A.scheme) ^ N).left).H 1 z = 0 := by
  let : PathConnectedSpace (AnalyticPoints A s) := analyticPathConnected A s
  apply (Arch.bijective_EB (abelianSFT A) (Sp.pt s) N 1).injective
  rw [map_zero (Arch.EB (abelianSFT A).π (Sp.pt s) (ZMod N) 1)]
  change Arch.EB (abelianSFT A).π (Sp.pt s) (ZMod N) 1
    ((Et.pull (ZMod N) (multiplicationBy A N).hom).H 1 z) = 0
  rw [Arch.EB_pull, multiplicationBy_an, ← Betti.pullH_apply, Betti.pullH_zsmul_one]
  change (N : ℤ) • ((Betti.pullH (ZMod N) (ContinuousMap.id (AnalyticPoints A s)) 1)
    (Arch.EB (abelianSFT A).π (Sp.pt s) (ZMod N) 1 z)) = 0
  rw [← Int.cast_smul_eq_zsmul (R := ZMod N)]
  simp

end
end MumfordTateAbelian.DivisionTorsor
