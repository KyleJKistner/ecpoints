-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Geometric.Splitting
import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.FieldExtensionPoints
import OAI.NumberTheory.Transcendence.Geo.Point.Basic

/-! # Locally constant labels for finite étale groups -/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Constant.GroupMaps
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Geometric.Splitting.GeometricSplitting
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison.FieldExtensionPoints

namespace MumfordTateAbelian.DivisionTorsor

noncomputable section

variable {k : Type} [Field k] {H : Over (Sp k)} [GrpObj H]

/-- A trivialization of the functor of points of a finite étale group. -/
structure ConstantGroupModel (H : Over (Sp k)) [GrpObj H] where
  labels : Type
  [group : Group labels]
  iso : constantGroupFunctor (Sp k) labels ≅ yonedaGrpObj H

attribute [instance] ConstantGroupModel.group

variable (H) in
/-- Finite étale groups over a separably closed field have a constant model. -/
def finiteEtaleConstantGroupModel [IsSepClosed k] [IsFinite H.hom] [Etale H.hom] :
    ConstantGroupModel H :=
  Classical.choice (by
    obtain ⟨G, Ggroup, _, ⟨e⟩⟩ := exists_constant_groupIso H
    exact ⟨{ labels := G, group := Ggroup, iso := e }⟩)

namespace ConstantGroupModel

variable (e : ConstantGroupModel H)

private def rationalPoint (a : e.labels) : Over.mk (𝟙 (Sp k)) ⟶ H :=
  e.iso.hom.app (op (Over.mk (𝟙 (Sp k)))) (LocallyConstant.const (Sp k) a)

/-- A point over a test scheme has a locally constant label by rational points. -/
def label {W : Over (Sp k)} (d : W ⟶ H) : LocallyConstant W.left (Over.mk (𝟙 (Sp k)) ⟶ H) :=
  LocallyConstant.map e.rationalPoint (e.iso.inv.app (op W) d)

/-- The rational label at a field-valued point base-changes to the corresponding point. -/
lemma label_pull {W : Over (Sp k)} (d : W ⟶ H) {Ω : Type} [Field Ω]
    (b : Sp Ω ⟶ Sp k) (s : Over.mk b ⟶ W) :
    fieldTestMap b ≫ e.label d (s.left (default : Sp Ω)) = s ≫ d := by
  let u : LocallyConstant W.left e.labels := e.iso.inv.app (op W) d
  let a := u (s.left (default : Sp Ω))
  let F := constantGroupFunctor (Sp k) e.labels
  let c : LocallyConstant (Sp k) e.labels := LocallyConstant.const (Sp k) a
  have hleft := ConcreteCategory.congr_hom (e.iso.hom.naturality (fieldTestMap b).op) c
  change (e.iso.hom.app (op (Over.mk b))) ((F.map (fieldTestMap b).op) c) =
    fieldTestMap b ≫ e.rationalPoint a at hleft
  have hr := ConcreteCategory.congr_hom (e.iso.hom.naturality s.op) u
  change (e.iso.hom.app (op (Over.mk b))) ((F.map s.op) u) = s ≫ (e.iso.hom.app (op W)) u at hr
  have hu : (e.iso.hom.app (op W)) u = d :=
    ConcreteCategory.congr_hom (e.iso.inv_hom_id_app (op W)) d
  have h : (F.map (fieldTestMap b).op) c = (F.map s.op) u := by
    change (LocallyConstant.comap ⟨(fieldTestMap b).left, (fieldTestMap b).left.continuous⟩ c) =
      (LocallyConstant.comap ⟨s.left, s.left.continuous⟩ u)
    ext w
    change a = u (s.left w)
    exact congrArg (fun w : Sp Ω => u (s.left w)) (Subsingleton.elim _ _)
  change fieldTestMap b ≫ e.rationalPoint a = s ≫ d
  rw [← hleft, h, hr, hu]

end ConstantGroupModel

end
end MumfordTateAbelian.DivisionTorsor
