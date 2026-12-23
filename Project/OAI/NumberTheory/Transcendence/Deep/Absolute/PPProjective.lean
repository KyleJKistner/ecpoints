module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange

/-!
Compatibility with model evaluation: version for smooth projective
diagrams.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep
open Arith.Local LogFam Geo

namespace Period

variable {p : ℕ} [Fact p.Prime]
  {J : Type*} [Category* J]
  (Z : J ⥤ SchFT (Qpbar p)) (Y : Cell J) (i : ℤ)

attribute [local irreducible] CxSh.Arrow.rg CxSh.god Coeffs.Arrow.hcell

open Piece Deligne

private lemma through_views {I V : Type*} [Category* I] [Category* V]
    {S : Sites I} {T : Sites V} (B : J ⥤ I) (C : Cell J) (t : ℤ) (F : I ⥤ V)
    (P : Coeffs S) (Q : Coeffs T) (f : P.Arrow (Q.pre F))
    (A : Iᵒᵖ ⥤ Cx) (D : Vᵒᵖ ⥤ Cx)
    (ha : P.Rsections = A) (hd : Q.Rsections = D)
    (g : Cx.NatX A (F.op ⋙ D)) (hg : HEq f.rg g)
    (v : (P.pre B).hcell C t ≃+ Piece.H B C t A)
    (w : (Q.pre (B ⋙ F)).hcell C t ≃+ Piece.H (B ⋙ F) C t D)
    (hv : HEq (view B C t P) v) (hw : HEq (view (B ⋙ F) C t Q) w)
    (x : (P.pre B).hcell C t) :
    w ((f.pre B).hcell C t x) = Piece.map B C t g (v x) := by
  subst A
  subst D
  have eg : f.rg = g := eq_of_heq hg
  have ev : view B C t P = v := eq_of_heq hv
  have ew : view (B ⋙ F) C t Q = w := eq_of_heq hw
  subst g
  subst v
  subst w
  exact view_over B C t F (Q := Q) f x

private lemma pairSections (p : ℕ) [Fact p.Prime] :
    (coeffs (snF p)).Rsections = Log (Qpbar p) :=
  (DR_eq (snF p)).symm.trans (Log_eq _).symm

private lemma openSections (p : ℕ) [Fact p.Prime] :
    (coeffs (ofSFT (Sp (Qpbar p)))).Rsections = N (Qpbar p) :=
  (DR_eq (ofSFT (Sp (Qpbar p)))).symm.trans (N_eq _).symm

private lemma heq_apps {A D A' D' : J ⥤ Cx} (u : Cx.NatX A D) (v : Cx.NatX A' D')
    (ha : A = A') (hd : D = D') (h : ∀ j, HEq (u.app j) (v.app j)) : HEq u v := by
  subst A'
  subst D'
  exact heq_of_eq (Cx.NatX.ext fun j => eq_of_heq (h j))

private lemma hyper_app_heq (T : DiffSpace.SheafTheory) {A D : J ⥤ DiffSpace}
    (η : A ⟶ D) (j : Jᵒᵖ) :
    HEq ((T.nat η).rg.app j) ((T.hyper.nat η).app j) :=
  HEq.rfl

private lemma hyper_map_heq (T : DiffSpace.SheafTheory) {A D : J ⥤ DiffSpace} (η : A ⟶ D) :
    HEq (T.nat η).rg (T.hyper.nat η) :=
  heq_apps _ _ (T.hyper_eval D).symm (T.hyper_eval A).symm (hyper_app_heq T η)

private lemma rg_heq_coeff {S : LogSch} {A D : J ⥤ LogFam S} (f : DMap A D (𝟙 S)) :
    HEq f.coeffArrow.rg (DiffSpace.deRham.nat f.spacesMap).rg :=
  HEq.rfl

private lemma rg_heq_eval {S : LogSch} {A D : J ⥤ LogFam S} (f : DMap A D (𝟙 S)) :
    HEq f.coeffArrow.rg (f.eval DiffSpace.derived) :=
  (rg_heq_coeff f).trans (hyper_map_heq DiffSpace.deRham f.spacesMap)

private lemma pair_eval (F : DiffSpace.Theory) (K : Type) [CommRing K] :
    HEq ((DMap.ofHom (SnPair.logJNat (Sp K))).eval F) (logsOpen F K) :=
  HEq.rfl

private lemma pairArrow (p : ℕ) [Fact p.Prime] :
    HEq (DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).coeffArrow.rg
      (LogOpen (Qpbar p)) :=
  (rg_heq_eval (DMap.ofHom (SnPair.logJNat (Sp (Qpbar p))))).trans
    (pair_eval DiffSpace.derived (Qpbar p))

/-- Cohomology on a log diagram before the particular family is selected. -/
def diagramView {I : Type*} [Category* I] {S : LogSch}
    (B : J ⥤ I) (C : Cell J) (t : ℤ) (P : I ⥤ LogFam S) :
    (coeffs (B ⋙ P)).hcell C t ≃+
      Piece.H B C t (LogFam.eval DiffSpace.derived P) :=
  Piece.view B C t (coeffs P)

private lemma diagramView_heq {I : Type*} [Category* I] {S : LogSch}
    (B : J ⥤ I) (C : Cell J) (t : ℤ) (P : I ⥤ LogFam S) :
    HEq (view B C t (coeffs P)) (diagramView B C t P) :=
  HEq.rfl

private lemma snView_heq (B : J ⥤ SNC (Qpbar p)) (C : Cell J) (t : ℤ) :
    HEq (view B C t (coeffs (snF p))) (snView B C t) :=
  (diagramView_heq B C t (snF p)).trans
    (show HEq (diagramView B C t (snF p)) (snView B C t) from HEq.rfl)

def openView :
    (coeffs (openUnits Z)).hcell Y i ≃+
      Piece.H Z Y i (N (Qpbar p)) :=
  diagramView Z Y i (ofSFT (Sp (Qpbar p)))

/-- The map of cohomology on the diagram to the de Rham group. -/
def openClass :
    (coeffs (openUnits Z)).hcell Y i →+ (Y.map Z).HD i :=
  ((Y.map Z).fromN i).toAddMonoidHom.comp
    ((Piece.pin Z Y i _).symm.toAddMonoidHom.comp
      (openView Z Y i).toAddMonoidHom)

lemma openClass_apply (x) :
    openClass Z Y i x =
      (Y.map Z).fromN i ((pin Z Y i (N (Qpbar p))).symm (openView Z Y i x)) :=
  rfl

lemma pin_openClass (x) :
    pin Z Y i (dR (Qpbar p)) (openClass Z Y i x) =
      map Z Y i (dRunit (Qpbar p)) (openView Z Y i x) := by
  rw [openClass_apply, Cell.fromN_apply, ← map_pin, AddEquiv.apply_symm_apply]

variable (X : J ⥤ SNC (Qpbar p))

lemma pin_snClass (x) :
    pin (X ⋙ openF p) Y i (dR (Qpbar p)) (snClass X Y i x) =
      map X Y i (LogToD (Qpbar p)) (snView X Y i x) :=
  pin_record ..

abbrev snJ : openUnits (X ⋙ openF p) ⟶ X ⋙ snF p :=
  Functor.whiskerLeft X (SnPair.logJNat _)

set_option maxHeartbeats 1200000 in
lemma openView_snJ (x) :
    openView (X ⋙ openF p) Y i ((DMap.ofHom (snJ X)).coeffArrow.hcell Y i x) =
      map X Y i (LogOpen (Qpbar p)) (snView X Y i x) :=
  through_views X Y i (openF p) (coeffs (snF p)) (coeffs (ofSFT (Sp (Qpbar p))))
    (DMap.ofHom (SnPair.logJNat (Sp (Qpbar p)))).coeffArrow
    (Log (Qpbar p)) (N (Qpbar p)) (pairSections p) (openSections p)
    (LogOpen (Qpbar p)) (pairArrow p) (snView X Y i) (openView (X ⋙ openF p) Y i)
    (snView_heq X Y i) (diagramView_heq (X ⋙ openF p) Y i (ofSFT (Sp (Qpbar p)))) x

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space

lemma snClass_open (x) :
    openClass (X ⋙ openF p) Y i ((DMap.ofHom (snJ X)).coeffArrow.hcell Y i x) =
      snClass X Y i x := by
  apply (pin _ Y i (dR (Qpbar p))).injective
  rw [pin_openClass, pin_snClass, openView_snJ, LogToD, map_comp]
  rfl

lemma hcell_split {S : LogSch} {F G : J ⥤ LogFam S}
    (η : F ⟶ G) (ε : G ⟶ F) (e : η ≫ ε = 𝟙 _) (x) :
    (DMap.ofHom η).coeffArrow.hcell Y i ((DMap.ofHom ε).coeffArrow.hcell Y i x) = x := by
  have h : (DMap.ofHom η).coeffArrow.comp (DMap.ofHom ε).coeffArrow =
      .id _ := by
    rw [← DMap.coeffArrow_comp, ← DMap.coeffArrow_id]
    exact DMap.coeffArrow_congr _ _ fun j => congrArg (fun u => ((DMap.ofHom u).app j).hom) e
  rw [← AddMonoidHom.comp_apply, ← Coeffs.Arrow.hcell_comp, h, Coeffs.Arrow.hcell_id]; rfl

variable (hs : ∀ j, Smooth (Z.obj j).π) (hp : ∀ j, IsProjective (Z.obj j).π)

@[implicit_reducible]
def projective (hs : ∀ j, Smooth (Z.obj j).π) (hp : ∀ j, IsProjective (Z.obj j).π) :
    J ⥤ SNC (Qpbar p) where
  obj j := SnPair.compact (Z.obj j)
  map f := SnPair.compactMap (Z.map f)
  map_id j := SnPair.Hom.ext (Z.map_id j)
  map_comp f g := SnPair.Hom.ext (Z.map_comp f g)

abbrev forgetProjective : projective Z hs hp ⋙ snF p ⟶ openUnits Z :=
  Functor.whiskerLeft (projective Z hs hp) (SnPair.logForgetNat _)

lemma split_projective :
    snJ (projective Z hs hp) ≫ forgetProjective Z hs hp = (𝟙 (openUnits Z)) :=
  NatTrans.ext (funext fun j =>
    ((projective Z hs hp).obj j).logJ_logForget.trans ((ofSFT _).map_id _))

lemma projective_open (x) :
    snClass (projective Z hs hp) Y i ((DMap.ofHom (forgetProjective Z hs hp)).coeffArrow.hcell Y i x)
      = openClass Z Y i x :=
  (snClass_open Y i (projective Z hs hp) _).symm.trans
    (congrArg (openClass Z Y i) (hcell_split Y i _ _ (split_projective Z hs hp) x))

end Period

open Period

lemma PP.ticket (pp : PP) [pp.Model]
    {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J]
    {Z : J ⥤ SchFT (Qpbar p)} {Y : Cell J} {i : ℤ} {M : J ⥤ LogSch}
    {B : Type} [CommRing B] {c : LogSch.DChart (Prelog.units B).bundle M} {α : B →+* W p}
    {m : total (openUnits Z) ⟶ M} {l : LogCenters (Z ⋙ arith p) .small M}
    (hs : ∀ j, Smooth (Z.obj j).π) (hp : ∀ j, IsProjective (Z.obj j).π)
    (sq : ∀ j, (m.app j).hom = l.inc j) {hm : OverModel c α m} (hl : OverCenter c α l)
    {L : ℕ} {x} {y} (r : hm.Agrees (permits_units Z) L x y) :
    Ticket pp L hl (openClass Z Y i x) y := by
  rw [← projective_open Z Y i hs hp]
  refine Model.sn (X := projective Z hs hp) (l := l) ?_ hl
    (r.pre (permits_sn (projective Z hs hp)) (forgetProjective Z hs hp))
  intro j
  change 𝟙 _ ≫ 𝟙 _ ≫ (m.app j).hom = l.inc j
  rw [Category.id_comp, Category.id_comp, sq]

end OAI.NumberTheory.Transcendence.Deep
