-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import OAI.NumberTheory.Transcendence.Geo.Cx.TowerDies
import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
import OAI.NumberTheory.Transcendence.Geo.Topos.CechNerve

/-! # Čech classes for division torsors -/

open OAI.NumberTheory.Transcendence

namespace MumfordTateAbelian

noncomputable section

namespace DivisionTorsor

variable {S : Site} {U V : Sh S} (a : V.Hom U) (A : AbSh S)

/-- Cochains on the double overlap which satisfy the Čech cocycle equation. -/
abbrev OverlapCocycles :=
  ((((Sh.cech.nerve a).sec (A.single 0)).tower.d 1).f 0).ker

private abbrev sections := (Sh.cech.nerve a).sec (A.single 0)
private abbrev cochains := (Sh.cech.nerve a).cochains (A.single 0)

private def totalCycle (z : OverlapCocycles a A) : (sections a A).tot.cycles 1 :=
  ⟨(sections a A).tower.entry (i := 1) (j := 0) 1 rfl z, by
    change (sections a A).tot.d (j := 2) rfl _ = 0
    have hz : ((sections a A).tower.d 1).f 0 z = 0 := z.property
    rw [Cx.Tower.d_entry, hz,
      (A.cycle_single_section (Sh.cech a 1) 0 z).d_zero]
    simp⟩

private lemma totalCycle_isCycle (z : OverlapCocycles a A) :
    (sections a A).tot.Cycle (totalCycle a A z).val := (totalCycle a A z).property

private lemma totalCycle_add (x y : OverlapCocycles a A) :
    totalCycle a A (x + y) = totalCycle a A x + totalCycle a A y := by
  apply Subtype.ext
  exact map_add ((sections a A).tower.entry (i := 1) (j := 0) 1 rfl) x.val y.val

private abbrev augmentation :=
  (cochains a A).aug _ ((Sh.cech.isAug a).cochains (A.single 0))

private lemma augmentation_qiso (ha : ∀ p, Function.Surjective (a p)) :
    (augmentation a A).Qiso :=
  Sh.cech.qiso_aug a ha (A.single 0) ⟨0, AbSh.single.isGE A 0⟩

/-- A cocycle on an epimorphic cover gives a class in degree-one sheaf cohomology. -/
def classOfCocycle (ha : ∀ p, Function.Surjective (a p)) :
    OverlapCocycles a A →+ A.HOn U 1 :=
  let e := AddEquiv.ofBijective ((augmentation a A).H 1) (augmentation_qiso a A ha 1)
  e.symm.toAddMonoidHom.comp <|
    (((Sh.cech.nerve a).into (A.single 0)).tot.H 1).comp <|
      { toFun := fun z => (sections a A).tot.cyclesCl 1 (totalCycle a A z)
        map_zero' := by
          rw [← map_zero ((sections a A).tot.cyclesCl 1)]
          congr 1
          apply Subtype.ext
          exact map_zero ((sections a A).tower.entry (i := 1) (j := 0) 1 rfl)
        map_add' := fun x y => by
          rw [totalCycle_add, map_add] }

private lemma classOfCocycle_spec (ha : ∀ p, Function.Surjective (a p))
    (z : OverlapCocycles a A) :
    (augmentation a A).H 1 (classOfCocycle a A ha z) =
      (((Sh.cech.nerve a).into (A.single 0)).tot.H 1)
        ((sections a A).tot.cyclesCl 1 (totalCycle a A z)) :=
  (AddEquiv.ofBijective ((augmentation a A).H 1) (augmentation_qiso a A ha 1)).apply_symm_apply _

section Pullback

variable {T : Site} {P Q : Sh T} (b : Q.Hom P) (B : AbSh T) (f : A.Arrow B)
variable (j : Sh.Piece f.base U P) (k : Sh.Piece f.base V Q)
variable (h : ∀ p x, j.app p (b p x) = a _ (k.app p x))

private abbrev overlapMap := (Sh.cech.piece a b j k h).sec (f.single 0)

/-- The cocycle pulled back along a square of covers and a coefficient map. -/
def pullCocycle (z : OverlapCocycles a A) : OverlapCocycles b B :=
  ⟨((overlapMap a A b B f j k h).app 1).f 0 z.val, by
    change ((sections b B).tower.d 1).f 0
      (((overlapMap a A b B f j k h).app 1).f 0 z.val) = 0
    have e := Cx.Hom.congr_f ((overlapMap a A b B f j k h).tower.comm 1) z.val
    simpa only [Cx.Hom.comp_f, AddMonoidHom.comp_apply, Cx.Semi.Hom.tower_app,
      (show ((sections a A).tower.d 1).f 0 z.val = 0 from z.property), map_zero] using e⟩

set_option maxHeartbeats 1000000 in
/-- The class of a pulled-back cocycle is the pullback of its class. -/
theorem classOfCocycle_pull (ha : ∀ p, Function.Surjective (a p))
    (hb : ∀ p, Function.Surjective (b p)) (z : OverlapCocycles a A) :
    f.HOn j 1 (classOfCocycle a A ha z) =
      classOfCocycle b B hb (pullCocycle a A b B f j k h z) := by
  let piece := Sh.cech.piece a b j k h
  let u := f.single 0
  let x := totalCycle a A z
  apply (augmentation_qiso b B hb 1).injective
  have hcomm := Cx.Hom.congr_H (piece.cochains_aug u
    (Sh.cech.isAug a) (Sh.cech.isAug b) j
    (fun p y => Sh.cech.aug_piece a b j k h 0 p y)) (classOfCocycle a A ha z)
  simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] at hcomm
  change (augmentation b B).H 1 (f.HOn j 1 (classOfCocycle a A ha z)) =
    (piece.cochains u).tot.H 1 ((augmentation a A).H 1 (classOfCocycle a A ha z)) at hcomm
  rw [hcomm, classOfCocycle_spec, classOfCocycle_spec]
  have he := Cx.Hom.congr_H (congrArg Cx.Semi.Hom.tot (piece.into u))
    ((sections a A).tot.cyclesCl 1 x)
  simp only [Cx.Semi.Hom.tot_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply] at he
  rw [← he]
  have hm : (piece.sec u).tot.f 1 x.val =
      (totalCycle b B (pullCocycle a A b B f j k h z)).val := by
    change (piece.sec u).tower.tot.f 1 ((sections a A).tower.entry (i := 1) (j := 0) 1 rfl z.val) =
      (sections b B).tower.entry (i := 1) (j := 0) 1 rfl (((piece.sec u).app 1).f 0 z.val)
    exact (piece.sec u).tower.tot_entry (i := 1) (j := 0) 1 rfl z.val
  have hclasses : (piece.sec u).tot.H 1 ((sections a A).tot.cyclesCl 1 x) =
      (sections b B).tot.cyclesCl 1 (totalCycle b B (pullCocycle a A b B f j k h z)) := by
    rw [Cx.cyclesCl_apply, Cx.cyclesCl_apply, Cx.Hom.H_cl _ x.property, hm]
  exact congrArg (fun y => (((Sh.cech.nerve b).into (B.single 0)).tot.H 1) y) hclasses

end Pullback

section Exactness

private lemma cochains_eq_entry {X : ℕ → Cx} (T : Cx.Tower X)
    (hX : ∀ i, (X i).IsGE 0) {p : ℕ} (x : T.tot.E (p : ℤ))
    (hx : Cx.Tower.InFil p x) :
    x = T.entry p rfl (Cx.Tower.eval p x) := by
  apply Cx.Tower.tot_ext
  intro q
  rcases lt_trichotomy q p with hq | rfl | hq
  · rw [Cx.Tower.eval_entry_ne hq.ne, hx q hq]
  · simp
  · exact (hX q _ (by dsimp only [Cx.Tower.vdeg]; omega)).elim _ _

private lemma cochains_isGE (i : ℕ) :
    ((A.single 0).cochains (Sh.cech a i)).IsGE 0 :=
  (AbSh.single.isGE A 0).cochains _

private lemma liftClosedSection (W : Sh S) {x : ((A.single 0).cochains W).E 0}
    (hx : ((A.single 0).cochains W).Cycle x) :
    ∃ z, ((A.single 0).intoCochains W).f 0 z = x := by
  obtain ⟨z, hz, _⟩ := CxSh.exists_intoCochains W (AbSh.single.isGE A 0)
    (i := 1) rfl x (hx.trans (map_zero _).symm)
  exact ⟨z, hz⟩

private lemma restriction_eq_edge (z : A.HOn U 1) :
    (cochains a A).tower.π.H 1 ((augmentation a A).H 1 z) =
      A.resH (Sh.cech.aug a 0) 1 z := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  exact Cx.Hom.congr_H (Cx.Tower.π_aug _ _) z

/-- The cocycles on the double overlap represent exactly the classes
which restrict to zero on the cover. -/
theorem classOfCocycle_exact (ha : ∀ p, Function.Surjective (a p)) :
    Function.Exact (classOfCocycle a A ha) (A.resH (Sh.cech.aug a 0) 1) := by
  intro z
  let T := (cochains a A).tower
  let f := ((Sh.cech.nerve a).into (A.single 0)).tower
  constructor
  · intro hz
    have he : T.π.H 1 ((augmentation a A).H 1 z) = 0 := (restriction_eq_edge a A z).trans hz
    obtain ⟨x, hxc, hxf, hcl⟩ := Cx.Tower.InFilH.one he
    let y := Cx.Tower.eval (T := T) 1 x
    have hx : x = T.entry (i := 1) (j := 0) 1 rfl y :=
      cochains_eq_entry T (cochains_isGE a A) (p := 1) x hxf
    have hy : ((A.single 0).cochains (Sh.cech a 1)).Cycle y := hxf.cycle hxc
    have hd : (T.d 1).f 0 y = 0 := by
      have e := hxc.d_zero (rfl : (1 : ℤ) + 1 = 2)
      rw [hx, T.d_entry_cycle rfl rfl hy] at e
      have w := congrArg (Cx.Tower.eval 2) e
      rw [Cx.Tower.eval_entry, map_zero] at w
      exact w
    obtain ⟨w, hw⟩ := liftClosedSection A _ hy
    have hw' : ((sections a A).tower.d 1).f 0 w = 0 := by
      apply (A.single 0).intoCochains_f_injective (Sh.cech a 2) 0
      rw [map_zero]
      have e := Cx.Hom.congr_f (f.comm 1) w
      change (T.d 1).f 0 (((A.single 0).intoCochains (Sh.cech a 1)).f 0 w) = _ at e
      rw [hw, hd] at e
      exact e.symm
    let c : OverlapCocycles a A := ⟨w, hw'⟩
    refine ⟨c, (augmentation_qiso a A ha 1).injective ?_⟩
    rw [classOfCocycle_spec, ← hcl, Cx.cyclesCl_apply,
      Cx.Hom.H_cl _ (totalCycle_isCycle a A c)]
    congr 1
    change f.tot.f 1 ((sections a A).tower.entry (i := 1) (j := 0) 1 rfl w) = x
    rw [f.tot_entry, hx]
    exact congrArg (T.entry (i := 1) (j := 0) 1 rfl) hw
  · rintro ⟨c, rfl⟩
    rw [← restriction_eq_edge, classOfCocycle_spec, Cx.cyclesCl_apply,
      Cx.Hom.H_cl _ (totalCycle_isCycle a A c),
      Cx.Hom.H_cl _ ((totalCycle_isCycle a A c).map f.tot)]
    change ((A.single 0).cochains (Sh.cech a 0)).cl
      (T.π.f 1 (f.tot.f 1 ((sections a A).tower.entry (i := 1) (j := 0) 1 rfl c.val))) = 0
    rw [f.tot_entry, Cx.Tower.π_f_apply, Cx.Tower.eval_entry_ne (by decide : (0 : ℕ) ≠ 1),
      map_zero, Cx.cl_zero]

/-- A Čech class vanishes precisely when the cocycle is a Čech coboundary. -/
theorem classOfCocycle_eq_zero_iff (ha : ∀ p, Function.Surjective (a p))
    (z : OverlapCocycles a A) : classOfCocycle a A ha z = 0 ↔
      ∃ s, ((sections a A).tower.d 0).f 0 s = z.val := by
  let T := (cochains a A).tower
  let f := ((Sh.cech.nerve a).into (A.single 0)).tower
  rw [← (augmentation_qiso a A ha 1).injective.eq_iff, map_zero,
    classOfCocycle_spec, Cx.cyclesCl_apply, Cx.Hom.H_cl _ (totalCycle_isCycle a A z),
    Cx.cl_eq_zero ((totalCycle_isCycle a A z).map f.tot), Cx.bdry_iff (rfl : (0 : ℤ) + 1 = 1)]
  change (∃ x, T.tot.d (i := 0) (j := 1) rfl x =
    f.tot.f 1 ((sections a A).tower.entry (i := 1) (j := 0) 1 rfl z.val)) ↔ _
  rw [f.tot_entry]
  change (∃ x, T.tot.d (i := 0) (j := 1) rfl x = T.entry (i := 1) (j := 0) 1 rfl
    (((A.single 0).intoCochains (Sh.cech a 1)).f 0 z.val)) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    let y := Cx.Tower.eval (T := T) 0 x
    have hy : ((A.single 0).cochains (Sh.cech a 0)).Cycle y := by
      have e := congrArg (Cx.Tower.eval 0) hx
      rw [Cx.Tower.eval_zero_d, Cx.Tower.eval_entry_ne (by decide : (0 : ℕ) ≠ 1)] at e
      exact e
    obtain ⟨w, hw⟩ := liftClosedSection A _ hy
    refine ⟨w, (A.single 0).intoCochains_f_injective (Sh.cech a 1) 0 ?_⟩
    have ex : x = T.entry (i := 0) (j := 0) 0 rfl y :=
      cochains_eq_entry T (cochains_isGE a A) (p := 0) x Cx.Tower.inFil_bot
    rw [ex, T.d_entry_cycle rfl rfl hy] at hx
    have e := congrArg (Cx.Tower.eval 1) hx
    have comm := Cx.Hom.congr_f (f.comm 0) w
    change (T.d 0).f 0 (((A.single 0).intoCochains (Sh.cech a 0)).f 0 w) = _ at comm
    rw [hw] at comm
    rw [Cx.Tower.eval_entry, Cx.Tower.eval_entry] at e
    exact comm.symm.trans e
  · rintro ⟨w, hw⟩
    let y := ((A.single 0).intoCochains (Sh.cech a 0)).f 0 w
    have hy : ((A.single 0).cochains (Sh.cech a 0)).Cycle y :=
      (A.cycle_single_section (Sh.cech a 0) 0 w).map
        ((A.single 0).intoCochains (Sh.cech a 0))
    refine ⟨T.entry (i := 0) (j := 0) 0 rfl y, ?_⟩
    rw [T.d_entry_cycle (i := 0) (j := 0) (k := 1) (p := 0) rfl rfl hy]
    apply congrArg (T.entry (i := 1) (j := 0) 1 rfl)
    have comm := Cx.Hom.congr_f (f.comm 0) w
    change (T.d 0).f 0 y = ((A.single 0).intoCochains (Sh.cech a 1)).f 0
      (((sections a A).tower.d 0).f 0 w) at comm
    exact comm.trans (congrArg _ hw)

end Exactness

attribute [local implicit_reducible] Sh.const

section ConstantTorsor

variable {G : Type*} [AddCommGroup G]

/-- The two lifts of a point specified by their ordered values. -/
def overlapPair (p : S.pt) (x y : V p) (e : a p x = a p y) : Sh.cech a 1 p :=
  ⟨![x, y], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e]⟩

private def overlapTriple (p : S.pt) (x y z : V p)
    (e : a p x = a p y) (f : a p y = a p z) : Sh.cech a 2 p :=
  ⟨![x, y, z], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e, f]⟩

/-- An epimorphic cover with a simply transitive action on each fiber
by a constant additive group. -/
structure ConstantTorsor where
  translation : G → V.Hom V
  over_translation : ∀ t p x, a p (translation t p x) = a p x
  translation_add : ∀ s t p x, translation (s + t) p x = translation t p (translation s p x)
  difference : (Sh.cech a 1).Hom (Sh.const S G)
  difference_translation : ∀ t p x,
    difference p (overlapPair a p x (translation t p x) (over_translation t p x).symm) = t
  translation_difference : ∀ p x,
    translation (difference p x) p (x.val 0) = x.val 1

namespace ConstantTorsor

variable {a} (T : ConstantTorsor a (G := G))

private def translatePair (t : G) : V.Hom (Sh.cech a 1) :=
  Sh.cech.lift a (![Sheets.id V.sheets, T.translation t] : Fin 2 → V.Hom V) (by
    intro p x i j
    fin_cases i <;> fin_cases j <;> simp [Sheets.id_app, T.over_translation])

@[simp] private lemma translatePair_apply (t : G) (p : S.pt) (x : V p) :
    T.translatePair t p x = overlapPair a p x (T.translation t p x) (T.over_translation t p x).symm := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

private abbrev delta (p : S.pt) (x : Sh.cech a 1 p) : G := T.difference p x

private lemma diff_add (p : S.pt) (x : Sh.cech a 2 p) :
    T.delta p ((Sh.cech.nerve a).face 0 p x) +
      T.delta p ((Sh.cech.nerve a).face 2 p x) =
      T.delta p ((Sh.cech.nerve a).face 1 p x) := by
  let d (i : Fin 3) := T.delta p ((Sh.cech.nerve a).face i p x)
  have he (i : Fin 3) : T.translation (d i) p (x.val (i.succAbove 0)) =
      x.val (i.succAbove 1) := T.translation_difference p ((Sh.cech.nerve a).face i p x)
  have h₂ : T.translation (d 2) p (x.val 0) = x.val 1 := he 2
  have h₀ : T.translation (d 0) p (x.val 1) = x.val 2 := he 0
  have h₁ : overlapPair a p (x.val 0) (T.translation (d 2 + d 0) p (x.val 0))
      (T.over_translation _ _ _).symm = (Sh.cech.nerve a).face 1 p x := by
    apply Subtype.ext
    funext j
    fin_cases j
    · rfl
    · change T.translation (d 2 + d 0) p (x.val 0) = x.val 2
      rw [T.translation_add, h₂, h₀]
  change d 0 + d 2 = d 1
  rw [add_comm]
  exact (T.difference_translation (d 2 + d 0) p (x.val 0)).symm.trans
    (congrArg (T.delta p) h₁)

end ConstantTorsor

variable {M : Type*} [AddCommGroup M]

private def valueOfSection {W : Sh S} (p : S.pt) (x : W p) :
    (((AbSh.const S M).single 0).sectionCx W).E 0 →+ M :=
  Cx.single.val.comp ((((AbSh.const S M).single 0).sectionEval W p x).f 0)

private lemma valueOfSection_injective {W : Sh S}
    {z w : (((AbSh.const S M).single 0).sectionCx W).E 0}
    (h : ∀ p x, valueOfSection (M := M) p x z = valueOfSection p x w) : z = w :=
  CxSh.section_ext fun p x => Subtype.ext (h p x)

private lemma cocycle_iff {z : (((AbSh.const S M).single 0).sectionCx (Sh.cech a 1)).E 0} :
    z ∈ OverlapCocycles a (AbSh.const S M) ↔
    ∀ p x, valueOfSection (M := M) p ((Sh.cech.nerve a).face 0 p x) z +
      valueOfSection p ((Sh.cech.nerve a).face 2 p x) z =
        valueOfSection p ((Sh.cech.nerve a).face 1 p x) z := by
  have h (p : S.pt) (x : Sh.cech a 2 p) :
      valueOfSection (M := M) p x ((((sections a (AbSh.const S M)).tower.d 1).f 0) z) =
      valueOfSection p ((Sh.cech.nerve a).face 0 p x) z -
        (valueOfSection p ((Sh.cech.nerve a).face 1 p x) z -
          valueOfSection p ((Sh.cech.nerve a).face 2 p x) z) := by
    simp only [Cx.Semi.tower_d, Cx.Semi.alt_succ, Cx.Semi.alt_nil, sub_zero]
    rfl
  change (((sections a (AbSh.const S M)).tower.d 1).f 0) z = 0 ↔ _
  constructor
  · intro e p x
    have hx := h p x
    rw [e, map_zero] at hx
    exact eq_sub_iff_add_eq.mp (sub_eq_zero.mp hx.symm)
  · intro e
    apply valueOfSection_injective
    intro p x
    rw [map_zero, h]
    exact sub_eq_zero.mpr (eq_sub_iff_add_eq.mpr (e p x))

namespace ConstantTorsor

variable {a} (T : ConstantTorsor a (G := G))

private def charSection (f : G →+ M) :
    (((AbSh.const S M).single 0).sectionCx (Sh.cech a 1)).E 0 :=
  let u : (Sh.const S G).Hom (Sh.const S M) := ⟨fun _ => f, Sheets.map_const S f⟩
  ⟨fun p x => Cx.single.mk 0 (f (T.difference p x)),
    (AbSh.single.mk 0 (AbSh.const S M)).map.comp (u.map.comp T.difference.map)⟩

private lemma charSection_value (f : G →+ M) (p : S.pt) (x : Sh.cech a 1 p) :
    valueOfSection (M := M) p x (T.charSection f) = f (T.delta p x) := rfl

/-- A character pushes the division cocycle to the corresponding constant coefficient. -/
def characterCocycle : (G →+ M) →+ OverlapCocycles a (AbSh.const S M) where
  toFun f := ⟨T.charSection f, (cocycle_iff a).mpr (by
    intro p x
    simp only [charSection_value]
    rw [← map_add]
    exact congrArg f (T.diff_add p x))⟩
  map_zero' := by
    apply Subtype.ext
    apply valueOfSection_injective
    intro p x
    change valueOfSection p x (T.charSection (0 : G →+ M)) = valueOfSection p x 0
    rw [map_zero, charSection_value]
    rfl
  map_add' f g := by
    apply Subtype.ext
    apply valueOfSection_injective
    intro p x
    change valueOfSection p x (T.charSection (f + g)) =
      valueOfSection p x (T.charSection f + T.charSection g)
    rw [map_add, charSection_value, charSection_value, charSection_value]
    rfl

private lemma charCocycle_eq (f : G →+ M) (p : S.pt) (x : Sh.cech a 1 p) :
    valueOfSection (M := M) p x (T.characterCocycle f).val = f (T.delta p x) := rfl

/-- The class obtained from a character by pushing out the cover. -/
def classOfCharacter (ha : ∀ p, Function.Surjective (a p)) : (G →+ M) →+ (AbSh.const S M).HOn U 1 :=
  (classOfCocycle a (AbSh.const S M) ha).comp T.characterCocycle

/-- A square of covers pulls back a torsor character class if the characters agree
on the induced map of differences on overlaps. -/
theorem classOfCharacter_pull {R : Site} {P Q : Sh R} {b : Q.Hom P}
    {H N : Type*} [AddCommGroup H] [AddCommGroup N]
    (T' : ConstantTorsor b (G := H)) (f : Geom R S) (c : M →+ N)
    (j : Sh.Piece f U P) (k : Sh.Piece f V Q)
    (h : ∀ p x, j.app p (b p x) = a _ (k.app p x))
    (ha : ∀ p, Function.Surjective (a p)) (hb : ∀ p, Function.Surjective (b p))
    (χ : G →+ M) (ψ : H →+ N)
    (agree : ∀ p x, c (χ (T.difference (f p) (((Sh.cech.piece a b j k h).app 1).app p x))) =
      ψ (T'.difference p x)) :
    (AbSh.Arrow.const f c).HOn j 1 (T.classOfCharacter ha χ) = T'.classOfCharacter hb ψ := by
  change (AbSh.Arrow.const f c).HOn j 1
    (classOfCocycle a (AbSh.const S M) ha (T.characterCocycle χ)) =
    classOfCocycle b (AbSh.const R N) hb (T'.characterCocycle ψ)
  rw [classOfCocycle_pull a (AbSh.const S M) b (AbSh.const R N) (AbSh.Arrow.const f c) j k h ha hb]
  congr 1
  apply Subtype.ext
  apply valueOfSection_injective
  intro p x
  exact agree p x

end ConstantTorsor

private def readSection {W : Sh S} (s : (((AbSh.const S M).single 0).sectionCx W).E 0) :
    W.Hom (Sh.const S M) :=
  ⟨fun p x => valueOfSection (M := M) p x s,
    (AbSh.single.val 0 (AbSh.const S M) 0).map.comp (((AbSh.const S M).single 0).map_sectionEval s)⟩

private lemma coboundary_value
    (s : (((AbSh.const S M).single 0).sectionCx (Sh.cech a 0)).E 0)
    (p : S.pt) (x : Sh.cech a 1 p) :
    valueOfSection (M := M) p x (((sections a (AbSh.const S M)).tower.d 0).f 0 s) =
      valueOfSection p ((Sh.cech.nerve a).face 0 p x) s -
      valueOfSection p ((Sh.cech.nerve a).face 1 p x) s := by
  rw [Cx.Semi.tower_d_zero, Cx.Hom.sub_f, AddMonoidHom.sub_apply, map_sub]
  rfl

private def overlapVertex : V.Hom (Sh.cech a 0) :=
  Sh.cech.lift a (fun _ => Sheets.id V.sheets) (fun _ _ _ _ => rfl)

private lemma overlapVertex_unique (p : S.pt) (x : Sh.cech a 0 p) :
    overlapVertex a p (x.val 0) = x := by
  apply Subtype.ext
  funext i
  have : i = 0 := Fin.eq_zero i
  subst i
  rfl

namespace ConstantTorsor

variable {a} (T : ConstantTorsor a (G := G))

variable (hconst : ∀ s : V.Hom (Sh.const S M), ∀ p x q y, s p x = s q y)
variable (p : S.pt) (x : V p)

private def readTranslation (z : OverlapCocycles a (AbSh.const S M)) (t : G) :
    V.Hom (Sh.const S M) := (readSection z.val).comp (T.translatePair t)

private abbrev readValue (z : OverlapCocycles a (AbSh.const S M)) (t : G)
    (q : S.pt) (y : V q) : M := T.readTranslation z t q y

private lemma translatePair_difference (q : S.pt) (y : Sh.cech a 1 q) :
    T.translatePair (T.delta q y) q (y.val 0) = y := by
  rw [translatePair_apply]
  apply Subtype.ext
  funext j
  fin_cases j
  · rfl
  · exact T.translation_difference q y

include hconst p x in
private def readCharacter (z : OverlapCocycles a (AbSh.const S M)) : G →+ M :=
  AddMonoidHom.mk' (fun t => T.readValue z t p x) (by
    intro s t
    let y := T.translation s p x
    let w := T.translation t p y
    let triple := overlapTriple a p x y w (T.over_translation s p x).symm (T.over_translation t p y).symm
    have e := (cocycle_iff a).mp z.property p triple
    have e₀ : (Sh.cech.nerve a).face 0 p triple = T.translatePair t p y := by
      apply Subtype.ext
      funext i
      fin_cases i <;> rfl
    have e₂ : (Sh.cech.nerve a).face 2 p triple = T.translatePair s p x := by
      apply Subtype.ext
      funext i
      fin_cases i <;> rfl
    have e₁ : (Sh.cech.nerve a).face 1 p triple = T.translatePair (s + t) p x := by
      apply Subtype.ext
      funext i
      fin_cases i
      · rfl
      · exact (T.translation_add s t p x).symm
    rw [e₀, e₁, e₂] at e
    change T.readValue z t p y + T.readValue z s p x =
      T.readValue z (s + t) p x at e
    have hh : T.readValue z t p y = T.readValue z t p x := hconst (T.readTranslation z t) p y p x
    rw [hh, add_comm] at e
    exact e.symm)

include hconst p x in
private lemma characterCocycle_surjective : Function.Surjective (T.characterCocycle (M := M)) := by
  intro z
  refine ⟨T.readCharacter hconst p x z, ?_⟩
  apply Subtype.ext
  apply valueOfSection_injective
  intro q y
  rw [charCocycle_eq]
  change T.readTranslation z (T.delta q y) p x = valueOfSection q y z.val
  rw [hconst (T.readTranslation z (T.delta q y)) p x q (y.val 0)]
  change valueOfSection q (T.translatePair (T.delta q y) q (y.val 0)) z.val = _
  rw [T.translatePair_difference]

include hconst p x in
/-- The torsor class remembers its character when the cover is connected. -/
theorem classOfCharacter_injective (ha : ∀ q, Function.Surjective (a q)) :
    Function.Injective (T.classOfCharacter (M := M) ha) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨s, hs⟩ := (classOfCocycle_eq_zero_iff a _ ha (T.characterCocycle f)).mp hf
  let r := (readSection s).comp (overlapVertex a)
  ext t
  let y := T.translatePair t p x
  have hy : T.delta p y = t := by
    change T.delta p (T.translatePair t p x) = t
    rw [translatePair_apply]
    exact T.difference_translation t p x
  have he := congrArg (valueOfSection p y) hs
  rw [coboundary_value, charCocycle_eq] at he
  change _ - _ = f (T.delta p y) at he
  rw [hy] at he
  have hw (i : Fin 2) : valueOfSection (M := M) p ((Sh.cech.nerve a).face i p y) s =
      r p (y.val (i.succAbove 0)) := by
    change valueOfSection p ((Sh.cech.nerve a).face i p y) s =
      valueOfSection p (overlapVertex a p (y.val (i.succAbove 0))) s
    exact congrArg (fun w : Sh.cech a 0 p => valueOfSection p w s)
      (overlapVertex_unique a p ((Sh.cech.nerve a).face i p y)).symm
  rw [hw 0, hw 1, hconst r, sub_self] at he
  exact he.symm

include hconst p x in
/-- Characters give all cohomology classes killed by restriction to the cover. -/
theorem classOfCharacter_exact (ha : ∀ q, Function.Surjective (a q)) :
    Function.Exact (T.classOfCharacter (M := M) ha) ((AbSh.const S M).resH (Sh.cech.aug a 0) 1) := by
  intro z
  constructor
  · intro hz
    obtain ⟨c, hc⟩ := (classOfCocycle_exact a (AbSh.const S M) ha z).mp hz
    obtain ⟨f, rfl⟩ := T.characterCocycle_surjective (hconst := hconst) (p := p) (x := x) c
    exact ⟨f, hc⟩
  · rintro ⟨f, rfl⟩
    exact (classOfCocycle_exact a (AbSh.const S M) ha _).mpr ⟨T.characterCocycle f, rfl⟩

end ConstantTorsor

end ConstantTorsor

end DivisionTorsor

end
end MumfordTateAbelian
