-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import OAI.NumberTheory.Transcendence.Deep.Et.Site
import OAI.NumberTheory.Transcendence.Geo.Topos.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Topology.LocallyConstant.Basic

/-! # Sections of constant sheaves on étale charts -/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence

namespace MumfordTateAbelian.DivisionTorsor

noncomputable section

variable {X : Scheme.{0}} (W : X.EtChart) {L : Type*}

namespace ConstantSections

private abbrev center {p : X.GeomPt} (x : p.Lift W.hom) : W.left := x.hom default

private abbrev centerPoint (w : W.left) : X.GeomPt := (OverPoint.ofPoint w).push W.hom

private def centerLift (w : W.left) : (centerPoint W w).Lift W.hom :=
  ⟨(OverPoint.ofPoint w).hom, rfl⟩

@[simp] private lemma center_centerLift (w : W.left) : center W (centerLift W w) = w :=
  OverPoint.center_ofPoint w

private lemma center_map {V : X.EtChart} (i : V ⟶ W) (p : X.GeomPt) (y : p.Lift V.hom) :
    center W ((EtSite X).map i p y) = i.left (center V y) := rfl

/-- A locally constant function on the chart gives a section of the constant sheaf. -/
def ofLocallyConstant (f : LocallyConstant W.left L) : ((EtSite X).yon W).Hom (Sh.const (EtSite X) L) :=
  Sheets.mkSec _ (fun _ x => f (center W x)) (by
    intro p x
    let U : W.left.Opens := ⟨{w | f w = f (center W x)}, f.isLocallyConstant.isOpen_fiber _⟩
    let V : X.EtChart := by
      letI : Etale W.hom := W.prop
      exact Scheme.EtChart.of (U.ι ≫ W.hom)
    let i : V ⟶ W := ⟨U.ι, rfl⟩
    obtain ⟨j, hj, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.ι x.hom
      ⟨center W x, rfl⟩ rfl
    let y : p.Lift V.hom := ⟨j, by rw [← Category.assoc, hj, x.fac]⟩
    refine ⟨V, y, i, OverPoint.Lift.ext hj, f (center W x), ?_⟩
    funext q z
    change f (U.ι (center V z)) = f (center W x)
    exact (center V z).property)

/-- Values of a constant-sheaf section are determined by the center of the geometric point. -/
lemma valueAtCenter (s : ((EtSite X).yon W).Hom (Sh.const (EtSite X) L))
    (p : X.GeomPt) (x : p.Lift W.hom) :
    s p x = s (centerPoint W (center W x)) (centerLift W (center W x)) := by
  obtain ⟨V, y, i, hi, r, hr⟩ := s.map.good p x
  have he : i.left (center V y) = (OverPoint.ofPoint (center W x)).center := by
    rw [OverPoint.center_ofPoint, ← hi, center_map]
  obtain ⟨u, _⟩ := (OverPoint.ofPoint (center W x)).exists_lift_of_center i.left (center V y) he
  let z : (centerPoint W (center W x)).Lift V.hom := ⟨u.hom, by
    rw [← i.w, ← Category.assoc, u.fac]⟩
  have hz : (EtSite X).map i (centerPoint W (center W x)) z = centerLift W (center W x) :=
    OverPoint.Lift.ext u.fac
  exact (congrArg (s p) hi.symm).trans <| (congrFun (congrFun hr p) y).trans <|
    (congrFun (congrFun hr (centerPoint W (center W x))) z).symm.trans <|
      congrArg (s (centerPoint W (center W x))) hz

/-- A section of a constant sheaf on an étale chart is locally constant on its scheme. -/
def toLocallyConstant (s : ((EtSite X).yon W).Hom (Sh.const (EtSite X) L)) :
    LocallyConstant W.left L :=
  ⟨fun w => s (centerPoint W w) (centerLift W w), IsLocallyConstant.iff_isOpen_fiber_apply.mpr (by
    intro w
    apply isOpen_iff_mem_nhds.mpr
    intro w' hw'
    obtain ⟨V, y, i, hi, r, hr⟩ := s.map.good (centerPoint W w') (centerLift W w')
    refine Filter.mem_of_superset ((i.left.isOpenMap _ isOpen_univ).mem_nhds ?_) ?_
    · refine ⟨center V y, trivial, ?_⟩
      rw [← center_map, hi, center_centerLift]
    · rintro _ ⟨v, _, rfl⟩
      let p := centerPoint V v
      let z := centerLift V v
      have ez : center W ((EtSite X).map i p z) = i.left v := by rw [center_map, center_centerLift]
      have hs := valueAtCenter W s p ((EtSite X).map i p z)
      rw [ez, congrFun (congrFun hr p) z] at hs
      have hw'' := congrFun (congrFun hr (centerPoint W w')) y
      rw [hi] at hw''
      exact hs.symm.trans (hw''.symm.trans hw'))⟩

/-- A constant-sheaf section on a connected chart has one value. -/
lemma value_eq [PreconnectedSpace W.left] (s : ((EtSite X).yon W).Hom (Sh.const (EtSite X) L))
    (p q : X.GeomPt) (x : p.Lift W.hom) (y : q.Lift W.hom) : s p x = s q y := by
  rw [valueAtCenter W s p x, valueAtCenter W s q y]
  exact (toLocallyConstant W s).isLocallyConstant.apply_eq_of_preconnectedSpace _ _

end ConstantSections

end
end MumfordTateAbelian.DivisionTorsor
