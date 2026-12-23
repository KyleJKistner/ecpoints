module

public import OAI.NumberTheory.Transcendence.Deep.Relative.Lens
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPProjective

/-!
# Evaluation at Teichmüller points

Compare the basin of period tensors to the absolute period map pp.
We use pp's model compatibility: first making the identification of
the de Rham class and center (so a ticket exists), then identifying
the evaluation itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Rel
open MeasureET MumfordTate.M PM Arith.Local PX
open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct

attribute [local instance] SchemeU.action
attribute [local irreducible] PM.tray TraySh.U TraySh.U.map TraySh.U.base
attribute [local irreducible] CxSh.Arrow.rg CxSh.sectionCx CxSh.god

open SchemeU Period

variable {p : ℕ} [Fact p.Prime]

section
variable {J : Type} [SmallCategory J] {A : Type} [CommRing A]
    {Z : J ⥤ SchFT (Qpbar p)}
    {M : J ⥤ SchFT A} {α : A →+* W p} {σ : A →+* Qpbar p}

private lemma diagram_read {I : Type*} [Category* I] {S : LogSch}
    (X : J ⥤ I) (P : I ⥤ LogFam S) {R : Type} [CommRing R]
    (α : R →+* S.X.𝒪.Sections) (Y : Cell J) (i : ℤ)
    (x : ((Y.map X).coh (LogFam.eval DiffSpace.derived P)).H i) :
    diagramView X Y i P (LogFam.hcoeff (X ⋙ P) α Y i
      ((Y.cohMapIso X (LogFam.eval DiffSpace.derived P)).hom.H i x)) =
      Piece.pin X Y i (LogFam.eval DiffSpace.derived P) x := rfl

private lemma wrapped_read {B : Type} [CommRing B] {S : LogSch}
    {X : J ⥤ LogFam S} {s : S.X ⟶ Sp B} {ρ : A →+* B}
    {j : spaceOf X ⟶ plain M} {m : ℕ} (h : SchemeU.Over M X s ρ j)
    (r : Ready X m) (Y : Cell J) (i : ℤ) (y : (u M m).hcell Y i) :
    LogFam.hcoeff X s.spSections Y i (ChartModel.wrapped h r Y i y) =
      (h.pullD r).hcell Y i y :=
  ChartModel.wrapped_apply h r Y i y

set_option maxHeartbeats 450000 in
lemma openClass_mapN (Y : Cell J) (i : ℤ) (x : (Y.map Z).HN i) :
    openClass Z Y i (LogFam.hcoeff (fam Z) (LogSch.spScalars (Qpbar p)) Y i (Y.mapN Z i x)) =
      (Y.map Z).fromN i x := by
  have h : openView Z Y i (LogFam.hcoeff (fam Z) (LogSch.spScalars (Qpbar p)) Y i (Y.mapN Z i x)) =
      Piece.pin Z Y i (Geo.N (Qpbar p)) x :=
    diagram_read Z (LogFam.ofSFT (Sp (Qpbar p))) (LogSch.spScalars (Qpbar p)) Y i x
  exact (openClass_apply Z Y i
    (LogFam.hcoeff (fam Z) (LogSch.spScalars (Qpbar p)) Y i (Y.mapN Z i x))).trans
    (congrArg ((Y.map Z).fromN i) ((congrArg (Piece.pin Z Y i (Geo.N (Qpbar p))).symm h).trans
      ((Piece.pin Z Y i (Geo.N (Qpbar p))).symm_apply_apply x)))

variable {j : spaceOf (fam Z) ⟶ plain M}
  (h : SchemeU.Over M (fam Z) (ident _) σ j) (e : generify α = σ)

include h e in
lemma overModel : OverModel (SchemeU.chart M) α (toLog j) := by
  intro i
  rw [geom_chart, e]
  exact (h i).trans (congrArg (_ ≫ ·) (Category.id_comp _))

lemma agrees {m : ℕ} (r : Ready (fam Z) m) (Y : Cell J) (i : ℤ)
    (y : (u M m).hcell Y i) :
    (overModel h e).Agrees (permits_units Z) m
      (LogFam.hcoeff (fam Z) (LogSch.spScalars (Qpbar p)) Y i (ChartModel.wrapped h r Y i y)) y := by
  subst σ
  change Matches (permits_units Z)
    (LogFam.hcoeff (fam Z) (LogSch.spScalars (Qpbar p)) Y i (ChartModel.wrapped h r Y i y))
    (((overModel h rfl).gen m).hcell Y i y)
  erw [wrapped_read, Over.pullD, CDGACoeffs.Map.hcell_post]
  exact Matches.full (permits_units Z) (r.level (ident _)) _

set_option maxHeartbeats 1200000 in
include e in
lemma ticket (pp : PP) [pp.Model] {m : ℕ} (r : Ready (fam Z) m)
    (hs : ∀ i, Smooth (Z.obj i).π) (hp : ∀ i, IsProjective (Z.obj i).π)
    {l : LogCenters (Z ⋙ arith p) .small (totalLog (fam M))}
    (hl : OverCenter (SchemeU.chart M) α l) (sq : ∀ i, j.app i = l.inc i)
    {Y : Cell J} {i : ℤ} {x : (Y.map Z).HN i} {y : (u M m).hcell Y i}
    (hx : Y.mapN Z i x = ChartModel.wrapped h r Y i y) :
    Ticket pp m hl ((Y.map Z).fromN i x) y := by
  have ht : Ticket pp m hl (openClass Z Y i
      (LogFam.hcoeff (fam Z) (LogSch.spScalars (Qpbar p)) Y i (ChartModel.wrapped h r Y i y))) y :=
    pp.ticket (m := toLog j) hs hp sq hl (agrees h e r Y i y)
  have he := (openClass_mapN Y i x).symm.trans
    (congrArg (fun z => openClass Z Y i (LogFam.hcoeff (fam Z) (LogSch.spScalars (Qpbar p)) Y i z)) hx)
  exact he.symm ▸ ht

end

variable {S : Stage} {d : Side} {K : TraceKit S.base.line S.a}
    (D : ChartModel S p (chart S d))

namespace ClosedPt

variable (q : ClosedPt S p) (g : K.Arrow q.pt)

abbrev lens (d) : Lens S p d :=
  (q.planet g).lens (belt_sub d (q.mem g))

abbrev coord (d : Side) : Qpbar p := (q.lens g d).z

abbrev here (d : Side) : S.At (chart S d) q.x (q.coord g d) := (q.lens g d).atPt

abbrev param (d : Side) : ℤ[X] →+* W p := integralAt (p * q.w d)

lemma generify_param (d) :
    generify (q.param d) = integralAt (p * q.coord g d) := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim ..)
  rw [generify, RingHom.comp_apply, param, integralAt_X, integralAt_X, map_mul, map_natCast]
  exact congrArg (fun x : Qpbar p => p * x) ((q.w_val d).trans (q.pl_z d g).symm)

abbrev fiber := S.fibers q.x

abbrev centers : LogCenters (q.fiber ⋙ arith p) .small (totalLog (fam D.G)) :=
  (q.lens g d).centers D

lemma overCenter : OverCenter (SchemeU.chart D.G) (q.param d) (q.centers D g) := by
  intro i
  rw [geom_chart, q.generify_param g]
  exact D.pointCart_over (q.here g d) i

lemma square (i) :
    (D.pointCart (q.here g d)).toNat.app i = (q.centers D g).inc i :=
  Eq.refl (((D.pointCart (q.here g d)).app i).hom)

lemma fiber_report {m : ℕ} (b : Bound S (chart S d) m) (y : D.H m) :
    S.fiberD q.x q.hx (D.report b y) = (S.markCell.map (S.fibers q.x)).fromN S.r
      (S.placeN q.hx (q.here g d) (D.toBundle b y)) := by
  rw [ChartModel.report, S.fiberD_rat _ _ (q.here g d), Stage.placeD, LinearMap.comp_apply]
  rfl

lemma getTicket (pp : PP) [pp.Model] {m : ℕ} (b : Bound S (chart S d) m)
    (y : D.H m) :
    Ticket (Y := S.markCell) (i := S.r) pp m (q.overCenter D g)
      (S.fiberD q.x q.hx (D.report b y)) y := by
  rw [q.fiber_report D g]
  exact ticket (overCart (D.pointCart (q.here g d)))
    ((q.generify_param g d).trans (Stage.scale_at (prime p) _).symm) pp
    (ChartModel.ready_point b (q.here g d) q.hx)
    (S.smooth_atPt q.x q.hx) (S.projective_atPt q.x)
    (q.overCenter D g) (q.square D g) (D.mapN_placeN b (q.here g d) q.hx y)

variable (m n : ℕ)

lemma lift_param :
    (liftW p (Lens.cut m) n).comp (q.param d) = (q.lens g d).lift m n := by
  apply Polynomial.ringHom_ext' (Subsingleton.elim ..)
  rw [RingHom.comp_apply, param, integralAt_X, map_mul, map_natCast, Lens.lift, liftParam_X]
  exact congrArg _ (q.teich_zs d g _ _).symm

lemma charting :
    ((baseW p).reindex q.fiber).evalChart p (Lens.cut m) n (q.param d) =
      (q.lens g d).charting m n := by
  rw [evalChart_const, q.lift_param g]; rfl

lemma evaluate :
    (q.overCenter D g).eval (Lens.cut m) n =
      (q.lens g d).evaluate D m n := by
  simp only [OverCenter.eval, ValBase.evalAlong, q.charting g]
  rfl

end ClosedPt

lemma basin_reflects [Primitive.{0, 0}] (pp : PP) [pp.Model] (m : ℕ)
    (b : Bound S (chart S d) m) :
    (basin K D m).Reflects pp b := by
  intro q g y
  obtain ⟨t, e, a⟩ := q.getTicket D g pp b y
  rw [e]
  congr 1
  apply ((q.planet g).sound m (belt_sub d (q.mem g))).ext
  intro n
  rw [basin_period]
  have w := a n
  rw [q.evaluate D g] at w
  exact w.symm

end OAI.NumberTheory.Transcendence.Deep.Rel
