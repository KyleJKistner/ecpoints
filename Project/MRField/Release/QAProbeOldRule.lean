import MRField.Release.QAProbeApplication
import MRField.Release.QAProbePhase

/-! From the recorded old span and the arithmetic portfolio to the
oldRule of QAProbeApplication. The hypotheses concern only the menu,
the numbers reserved in the program, and the accepted reports. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace QAProbe
open MRField MRField.Sampling MRField.Phase MRField.Arrays QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
open MRChecks.Layout MRChecks.Directions MRChecks.Tags MRChecks.Relabel
open Panel Record
open scoped Classical

namespace ReadingPlan
variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b ε : ℝ} {J : ℕ} {A : SAV.AbVar k}
  {T : Series s c (atLayer A p t (m+1)) a b J ε}
  {Γ Λ : Type} {W : Plan p l Λ}
  (P : ReadingPlan A m t W)
  (D : T.Family l) (he : 0 < ε) (hn : 1 < p^(m+1)) (M : ℕ → Fin l → Catalogue K)
  [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]
  (code : Question W ↪ ℕ) (r : (D.rich he hn (menus D M)).Program Γ Λ)
  (q anchor u : Vertex (Fin l))

abbrev queries := phaseTags W.J P.z P.o q anchor
abbrev gridTags := oldTags W.J P.z P.o q anchor u

def program : (D.rich he hn (menus D M)).Program Γ Λ :=
  fun d => install code (P.ask (D.panels d) hn (M d)) (r d)

variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]

def own (d : ℕ) (_ : Fin l) : Catalogue K := (P.portfolio (D.panels d)).catalogue

def Recorded : Prop :=
  ∀ᶠ d in atTop, (M d P.z).Includes (P.portfolio (D.panels d)).catalogue ∧
    Stores code (P.ask (D.panels d) hn (M d)) (r d)

theorem recorded_program
    (inc : ∀ᶠ d in atTop, (M d P.z).Includes (P.portfolio (D.panels d)).catalogue) :
    P.Recorded D he hn M code (P.program D he hn M code r) := by
  filter_upwards [inc] with d hd
  exact ⟨hd,stores_install _ _ _⟩

theorem recorded_own (r : (D.rich he hn (menus D (P.own D))).Program Γ Λ) :
    P.Recorded D he hn (P.own D) code (P.program D he hn (P.own D) code r) :=
  P.recorded_program D he hn (P.own D) code r (Eventually.of_forall fun _ => Catalogue.self _)

def accepts (Ω : Set (Observation W)) : Set (Records l Γ Λ) :=
  {ω | ∃ V ∈ Ω, report code (P.gridTags q anchor u) ω = some V}

omit act in
theorem accepts_test (Ω : Set (Observation W)) :
    P.accepts (Γ := Γ) code q anchor u Ω ∈ tests _ _ (mask (P.gridTags q anchor u)) :=
  report_test _ _ (fun i => ∃ V ∈ Ω, i = some V)

variable (hs : badPlaces A p ⊆ s.S) (hr : P.Recorded D he hn M code r)
  (ha : ∀ j, q j ≠ anchor j) (hu : ∀ j, anchor j ≠ u j)

include hs hr ha hu in
theorem rule {E : Set (Records l Γ Λ)} {Ω : Set (Observation W)}
    (accept : E ⊆ P.accepts code q anchor u Ω) :
    oldRule D he hn M r (fun d => P.portfolio (D.panels d)) q u P.z (anchor P.z)
      (mask (P.queries q anchor)) (phase code (P.queries q anchor) 0) E Ω := by
  filter_upwards [hr] with d hd
  obtain ⟨inc,stored⟩ := hd
  let F := D.panels d
  let event := (D.rich he hn (menus D M)).event d
  refine ⟨inc,P.refAt F hn (M d) q anchor,?_,?_,?_⟩
  · exact fun v w h => P.ref_old F hn (M d) q anchor (ha P.z) v w h
  · exact fun v => P.phase_zero F hn (M d) code (r d) event stored q anchor v
  intro v hv
  obtain ⟨V,hV,heq⟩ := accept hv
  have ev := P.reported F hn (M d) code (r d) event stored v (P.gridTags q anchor u)
  have h₁ := (P.seen_some F hn (M d) _ V).mp (ev.symm.trans heq)
  let idx := P.entry F (P.columns F hn (M d) q anchor u v) h₁.1
  refine ⟨idx,P.valid_entry F hs idx,?_,?_⟩
  · have eq : ((P.portfolio F).data idx).observed = V := (P.entry_span F idx).trans h₁.2
    exact eq.symm ▸ hV
  intro H hH g
  exact congrFun (P.swapped F hn (M d) q anchor u v ha hu H (mem_powerset.mp hH)) (incl h g)

include hs hr ha hu in
theorem displays_accepts (Ω : Set (Observation W)) :
    D.Displays he hn (menus D M) r (power (p^(m+1)) (Archive.bound W (Archive.precision W)))
      (cost (p^(m+1)) (Archive.bound W (Archive.precision W)) 3 s.S.card a)
      q u P.z (mask (P.queries q anchor)) (phase code (P.queries q anchor) 0)
      (P.accepts code q anchor u Ω) W Ω :=
  displayOld D he hn M r (fresh_mem _ _ _ _ _)
    (mem_erase.mpr ⟨fun e => ha _ (congrArg Prod.snd e.symm),anchor_mem _ _ _ _ _⟩)
    P.z_out (P.rule D he hn M code r q anchor u hs hr ha hu (Set.Subset.refl _))

include hs ha hu in
theorem displays_own (base : (D.rich he hn (menus D (P.own D))).Program Γ Λ)
    (Ω : Set (Observation W)) :
    D.Displays he hn (menus D (P.own D))
      (P.program D he hn (P.own D) code base)
      (power (p^(m+1)) (Archive.bound W (Archive.precision W)))
      (cost (p^(m+1)) (Archive.bound W (Archive.precision W)) 3 s.S.card a)
      q u P.z (mask (P.queries q anchor)) (phase code (P.queries q anchor) 0)
      (P.accepts code q anchor u Ω) W Ω :=
  P.displays_accepts D he hn (P.own D) code _ q anchor u hs
    (P.recorded_own D he hn code base) ha hu Ω

end ReadingPlan
end QAProbe
#print axioms QAProbe.ReadingPlan.recorded_program
#print axioms QAProbe.ReadingPlan.recorded_own
#print axioms QAProbe.ReadingPlan.accepts_test
#print axioms QAProbe.ReadingPlan.rule
#print axioms QAProbe.ReadingPlan.displays_accepts
#print axioms QAProbe.ReadingPlan.displays_own
