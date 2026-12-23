-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
import OAI.NumberTheory.Transcendence.Deep.Et.Slice
import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst

/-! # Restriction to an étale chart -/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence

namespace MumfordTateAbelian.DivisionTorsor

noncomputable section

variable {X Y : Scheme.{0}} (M : Type*) [AddCommGroup M]

/-- The two models for a constant additive sheaf in cohomology. -/
def etaleAbEquiv (X : Scheme.{0}) (i : ℤ) : (AbSh.const (EtSite X) M).H i ≃+ Et.cohom M X i := by
  let S := EtSite X
  let u := AbSh.single.toConst S 0 M
  let v := AbSh.single.fromConst S 0 M
  have hu : v.rg.comp u.rg = Cx.Hom.id _ := by
    rw [← CxSh.Hom.rg_comp, AbSh.single.fromConst_toConst, CxSh.Hom.rg_id]
  have hv : u.rg.comp v.rg = Cx.Hom.id _ := by
    rw [← CxSh.Hom.rg_comp, AbSh.single.toConst_fromConst, CxSh.Hom.rg_id]
  exact
    { u.rg.H i with
      invFun := v.rg.H i
      left_inv := fun z => by simpa using Cx.Hom.congr_H hu z
      right_inv := fun z => by simpa using Cx.Hom.congr_H hv z }

/-- The two constant-coefficient cohomology models identify simultaneous pullback
and change of coefficients. -/
theorem etaleAbEquiv_natural {N : Type*} [AddCommGroup N] (f : X ⟶ Y) (c : M →+ N)
    (i : ℤ) (z : (AbSh.const (EtSite Y) M).H i) :
    etaleAbEquiv N X i ((AbSh.Arrow.const (EtSite.map f) c).H i z) =
      (Et.post X c).H i ((Et.pull M f).H i (etaleAbEquiv M Y i z)) := by
  have e := congrArg CxSh.Arrow.rg (AbSh.single.toConst_natural 0 (EtSite.map f) c)
  rw [CxSh.Arrow.rg_comp, CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow, CxSh.Hom.rg_arrow,
    ← Et.rg_post_pull] at e
  change (AbSh.single.toConst (EtSite X) 0 N).rg.H i
      (((AbSh.Arrow.const (EtSite.map f) c).single 0).rg.H i z) =
    (Et.post X c).H i ((Et.pull M f).H i ((AbSh.single.toConst (EtSite Y) 0 M).rg.H i z))
  simpa only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] using Cx.Hom.congr_H (i := i) e z

/-- Pullback to an étale chart detects the restriction of a constant-coefficient class. -/
lemma chartRestriction_eq_zero_of_pull_eq_zero (f : X ⟶ Y) [Etale f] (i : ℤ)
    (a : ((EtSite Y).yon (Scheme.EtChart.of f)).Hom (Sh.const (EtSite Y) Unit))
    (z : (AbSh.const (EtSite Y) M).H i)
    (hz : (Et.pull M f).H i (etaleAbEquiv M Y i z) = 0) :
    (AbSh.const (EtSite Y) M).resH a i z = 0 := by
  let U := (EtSite Y).yon (Scheme.EtChart.of f)
  let u := AbSh.single.toConst (EtSite Y) 0 M
  let v := AbSh.single.fromConst (EtSite Y) 0 M
  have hleft : (v.onCochains U).comp (u.onCochains U) = Cx.Hom.id _ := by
    rw [← CxSh.Hom.onCochains_comp, AbSh.single.fromConst_toConst, CxSh.Hom.onCochains_id]
  have hu : Function.Injective ((u.onCochains U).H i) :=
    (show Function.LeftInverse ((v.onCochains U).H i) ((u.onCochains U).H i) from
      fun x => by simpa using Cx.Hom.congr_H hleft x).injective
  apply hu
  rw [map_zero]
  let w := CxSh.Arrow.const (EtSite.map f) (Cx.Hom.id (Cx.single 0 M))
  let k := EtSite.tautPiece f
  have hq : (w.onCochains k).Qiso :=
    w.qiso_onCochains_of_slice (EtSite.isSlice_tautPiece f) (fun _ _ => Cx.Hom.qiso_id)
  apply (hq i).injective
  rw [map_zero]
  have hcomp := Cx.Hom.congr_H (u.onCochains_res a) z
  simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] at hcomp
  change (u.onCochains U).H i ((AbSh.const (EtSite Y) M).resH a i z) =
    ((Et.coeff M Y).god.res a).H i (etaleAbEquiv M Y i z) at hcomp
  rw [hcomp, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Arrow.onCochains_post]
  have hk : k.post a = Sh.Piece.unit (EtSite.map f) (Sh.const _ Unit) := by
    apply Sh.Piece.ext
    intro p x
    exact Subsingleton.elim (α := Unit) _ _
  rw [hk]
  exact hz

end
end MumfordTateAbelian.DivisionTorsor
