import MRField.Release.QAProbeImage
import MRField.Release.QAProbeSheets
import MRField.MarkedCochains
import MRField.PanelPlace

/-! Arithmetic control of the cochain images. Inertia is tested upstairs on
all placements of each old sheet. Conjugating a placement accounts for
every attained state, without ramification hypotheses on the action. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace QAProbe
open MRField MRField.Sampling MRField.Sampling.Experiment.Axes.Panel
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Sites MRField.Euler
open MRField.Primes.Cells MRField.Symbols Local Finset IntermediateField
open MRChecks.Layout MRChecks.Cochains
open scoped Classical

variable {k : Type} [Field k] [NumberField k]
  {L K : IntermediateField ℚ ℂ} [NumberField L] [NumberField K] {h : Arch.number k ≤ L}
  {n p : ℕ} [Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {a b U ε : ℝ} {x i J l t B : ℕ} {E : Character k → Prop}
  {e : Experiment s c E x U a b i J ε} {r : e.Axes l}
  {P : e.Vector → Prop} (F : r.Panel P)
  {Λ : Type} {W : Plan p l Λ}

/-- Old places in the reserve, at outside slots or among the completed vertices. -/
def allowed (v : Fin t → F.Vertex) (w : FinPlace (Arch.number k)) : Prop :=
  w ∈ s.S ∨ (∃ u, r.old F.rest u = w) ∨ (∃ d j, F.prime (v d j) = w)

theorem under (v : Fin t → F.Vertex) {w : FinPlace (Arch.number k)}
    (hw : allowed F v w) : w.resPrime ∈ support F v := by
  rcases hw with hw | ⟨u,rfl⟩ | ⟨d,j,rfl⟩
  · exact mem_union_left _ (Sites.reserve _ hw)
  · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ u)))
  · apply mem_union_right
    refine mem_image.mpr ⟨(d,r.pos j),mem_univ _,?_⟩
    change (r.combine (F.rest,fun u => (v d u).val) (r.pos j)).val.1.resPrime = _
    rw [r.selected]
    rfl

abbrev incl (h : K ≤ L) := Subgroup.inclusion (GK_antitone h)

namespace Archive
variable (T : Archive W (GK K))

def ContinuousSheets : Prop :=
  ∀ d, IsLocallyConstant (T.sheet d).x ∧ IsLocallyConstant (T.sheet d).y ∧
    IsLocallyConstant (T.sheet d).b

def entry (h : K ≤ L) (hb : T.Bounded B) : Entry L where
  Y := T.Carrier
  finite := @Fintype.ofFinite _ (T.finite hb)
  f := T.rep.comp (incl h)

omit [NumberField K] [NumberField L] in
theorem entry_lc (h : K ≤ L) (hb : T.Bounded B) (hc : T.ContinuousSheets) :
    IsLocallyConstant (T.entry h hb).f :=
  (T.locallyConstant hb hc).comp_continuous
    (show Continuous (incl h) from continuous_subtype_val.subtype_mk _)

omit [NumberField K] [NumberField L] in
theorem entry_order (h : K ≤ L) (hb : T.Bounded B) :
    Nat.card (T.entry h hb).Y ≤ bound W B := T.card hb

/-- Only vanishing of the three cochains on unlisted inertia is required. -/
def Unramified (S : FinPlace K → Prop) : Prop :=
  ∀ (q : Nat.Primes) (ρ : qbar →+* Qpbar q), ¬ S (finPlace K ρ) →
    ∀ g ∈ inertiaAt K ρ, ∀ d, (T.sheet d).x g = 0 ∧
      (T.sheet d).y g = 0 ∧ (T.sheet d).b g = 0

omit [NumberField K] in
theorem state_one (d : Boxes W) :
    T.state d 1 = (0,0,0) := by
  have hx := ((T.old d.1 d.2).lawX d.1).crossed 1 1
  have hy := ((T.old d.1 d.2).lawY d.1).crossed 1 1
  simp only [one_mul,one_smul,left_eq_add] at hx hy
  have hb := (T.sheets d.1 d.2).hb 1 1
  simp only [d1,cup,one_smul,one_mul,sub_self,zero_add,hx,map_zero,AddMonoidHom.zero_apply] at hb
  simp only [state,sheet,hx,hy,hb]

omit [NumberField L] in
theorem entry_quiet (h : K ≤ L) (hb : T.Bounded B)
    {S : FinPlace K → Prop} {R : Finset Nat.Primes}
    (hs : ∀ w, S w → w.resPrime ∈ R) (hu : T.Unramified S) :
    Quiet (T.entry h hb).f R := by
  intro q hq ρ g hg
  apply T.rep_fixed
  intro d u
  let ρ' := ρ.comp u.val.toRingHom
  have out : ¬ S (finPlace K ρ') := by
    intro hw
    have he : (finPlace K ρ').resPrime = q := Subtype.ext (resPrime_finPlace K ρ')
    exact hq (he ▸ hs _ hw)
  have mem : u⁻¹ * incl h (resK L ρ g) * u ∈ inertiaAt K ρ' := by
    have mem' : g.val ∈ localGal K ρ' := by
      rw [mem_localGal,show ρ' = ρ.comp u.val.toRingHom from rfl,resQ_pre]
      exact (GK K).mul_mem ((GK K).mul_mem ((GK K).inv_mem u.prop)
        (GK_antitone h ((mem_localGal L ρ).mp g.prop))) u.prop
    exact ⟨⟨_,mem'⟩,hg,Subtype.ext (resQ_pre ρ u.val g.val)⟩
  obtain ⟨hx,hy,hb'⟩ := hu q ρ' out _ mem d
  rw [T.state_one]
  exact Prod.ext hx (Prod.ext hy hb')

end Archive

/-- Inertia at any chosen marking of a panel option. Inactive indices may use 1. -/
def optionInertia (g : GK (Arch.number k)) : Prop :=
  g = 1 ∨ ∃ (j : Fin l) (w : F.OptionAt j)
    (ρ : qbar →+* Qpbar (F.prime w).resPrime), g ∈ inertiaAt (Arch.number k) ρ

theorem stops {τ : GK (Arch.number k)} (ht : optionInertia F τ) (g : GK (Arch.number k)) :
    comm τ g ∈ (incl h).range := by
  have hm : τ ∈ GKrel (Arch.number k) L := by
    rcases ht with rfl | ⟨j,w,ρ,t,ht,rfl⟩
    · exact Subgroup.one_mem _
    exact (mem_localGal L ρ).mp (s.safe _ (F.outside w) ρ ht)
  have hc := (GKrel (Arch.number k) L).mul_mem hm
    (s.gal.conj_mem _ ((GKrel (Arch.number k) L).inv_mem hm) g)
  rw [← mul_assoc,← mul_assoc] at hc
  exact ⟨⟨_,hc⟩,rfl⟩

end QAProbe
#print axioms QAProbe.Archive.entry_quiet
#print axioms QAProbe.Archive.entry_lc
#print axioms QAProbe.stops
#print axioms QAProbe.under
