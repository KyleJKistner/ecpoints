import MRField.Release.QAProbeNativePhase
import MRField.Release.QAProbeShape
import MRField.Release.QAProbeApplication

/-! Native series program. The design at stage d uses that panel's
option marks and the same pair of normalized constituent choices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase MRField.Arrays QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
open MRChecks.Layout MRChecks.Directions MRChecks.Tags MRChecks.Relabel
open Panel Record
open scoped Classical

namespace Shape
variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b ε : ℝ} {J : ℕ} {A : SAV.AbVar k}
  {T : Series s c (atLayer A p t (m+1)) a b J ε}
  {Γ Λ : Type} {W : Plan p l Λ}
  (P : Shape A m t W)
  (D : T.Family l) (marks : ∀ d, ByOption (D.panels d)) (he : 0 < ε) (hn : 1 < p^(m+1)) (M : ℕ → Fin l → Catalogue K)
  (code : Question W ↪ ℕ) (r : (D.rich he hn (menus D M)).Program Γ Λ)
  (q anchor u : Vertex (Fin l))

abbrev stage (d : ℕ) := P.design (D.panels d) (marks d)

abbrev queries := phaseTags W.J P.z P.o q anchor
abbrev gridTags := oldTags W.J P.z P.o q anchor u

def program : (D.rich he hn (menus D M)).Program Γ Λ :=
  fun d => install code ((P.stage D marks d).ask hn (M d)) (r d)

variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]

def own (d : ℕ) (_ : Fin l) : Catalogue K := (P.stage D marks d).batch.catalogue

def Recorded : Prop :=
  ∀ᶠ d in atTop, (M d P.z).Includes (P.stage D marks d).batch.catalogue ∧
    Stores code ((P.stage D marks d).ask hn (M d)) (r d)

theorem recorded_program
    (inc : ∀ᶠ d in atTop, (M d P.z).Includes (P.stage D marks d).batch.catalogue) :
    P.Recorded D marks he hn M code (P.program D marks he hn M code r) := by
  filter_upwards [inc] with d hd
  exact ⟨hd,stores_install _ _ _⟩

theorem recorded_own (r : (D.rich he hn (menus D (P.own D marks))).Program Γ Λ) :
    P.Recorded D marks he hn (P.own D marks) code (P.program D marks he hn (P.own D marks) code r) :=
  P.recorded_program D marks he hn (P.own D marks) code r (Eventually.of_forall fun _ => Catalogue.self _)

def accepts (Ω : Set (Observation W)) : Set (Records l Γ Λ) :=
  {ω | ∃ V ∈ Ω, report code (P.gridTags q anchor u) ω = some V}

omit [NumberField k] in
theorem accepts_test (Ω : Set (Observation W)) :
    P.accepts (Γ := Γ) code q anchor u Ω ∈ tests _ _ (mask (P.gridTags q anchor u)) :=
  report_test _ _ (fun i => ∃ V ∈ Ω, i = some V)

variable (hr : P.Recorded D marks he hn M code r)
  (ha : ∀ j, q j ≠ anchor j) (hu : ∀ j, anchor j ≠ u j)

include hr ha hu in
theorem rule {E : Set (Records l Γ Λ)} {Ω : Set (Observation W)}
    (accept : E ⊆ P.accepts code q anchor u Ω) :
    oldRule D he hn M r (fun d => (P.stage D marks d).batch) q u P.z (anchor P.z)
      (mask (P.queries q anchor)) (phase code (P.queries q anchor) 0) E Ω := by
  filter_upwards [hr] with d hd
  obtain ⟨inc,stored⟩ := hd
  let L := P.stage D marks d
  let event := (D.rich he hn (menus D M)).event d
  refine ⟨inc,L.refAt hn (M d) q anchor,?_,?_,?_⟩
  · exact fun v w h => L.ref_old hn (M d) q anchor (ha P.z) v w h
  · exact fun v => L.phase_zero hn (M d) code (r d) event stored q anchor v
  intro v hv
  obtain ⟨V,hV,heq⟩ := accept hv
  have ev := L.reported hn (M d) code (r d) event stored v (P.gridTags q anchor u)
  have h₁ := (L.seen_some hn (M d) _ V).mp (ev.symm.trans heq)
  let idx := L.index (L.columns hn (M d) q anchor u v) h₁.1
  refine ⟨idx,L.valid idx,?_,?_⟩
  · have eq : (L.batch.data idx).observed = V := (L.observed idx).trans h₁.2
    exact eq.symm ▸ hV
  intro H hH g
  exact congrFun (L.swapped hn (M d) q anchor u v ha hu H (mem_powerset.mp hH)) (incl h g)

include hr ha hu in
theorem displays_accepts (Ω : Set (Observation W)) :
    D.Displays he hn (menus D M) r (power (p^(m+1)) (Archive.bound W (Archive.precision W)))
      (cost (p^(m+1)) (Archive.bound W (Archive.precision W)) 3 s.S.card a)
      q u P.z (mask (P.queries q anchor)) (phase code (P.queries q anchor) 0)
      (P.accepts code q anchor u Ω) W Ω :=
  displayOld D he hn M r (fresh_mem _ _ _ _ _)
    (mem_erase.mpr ⟨fun e => ha _ (congrArg Prod.snd e.symm),anchor_mem _ _ _ _ _⟩)
    P.z_out (P.rule D marks he hn M code r q anchor u hr ha hu (Set.Subset.refl _))

include ha hu in
theorem displays_own (base : (D.rich he hn (menus D (P.own D marks))).Program Γ Λ)
    (Ω : Set (Observation W)) :
    D.Displays he hn (menus D (P.own D marks))
      (P.program D marks he hn (P.own D marks) code base)
      (power (p^(m+1)) (Archive.bound W (Archive.precision W)))
      (cost (p^(m+1)) (Archive.bound W (Archive.precision W)) 3 s.S.card a)
      q u P.z (mask (P.queries q anchor)) (phase code (P.queries q anchor) 0)
      (P.accepts code q anchor u Ω) W Ω :=
  P.displays_accepts D marks he hn (P.own D marks) code _ q anchor u
    (P.recorded_own D marks he hn code base) ha hu Ω

end Shape
end QAProbe.Native
#print axioms QAProbe.Native.Shape.recorded_program
#print axioms QAProbe.Native.Shape.recorded_own
#print axioms QAProbe.Native.Shape.accepts_test
#print axioms QAProbe.Native.Shape.rule
#print axioms QAProbe.Native.Shape.displays_accepts
#print axioms QAProbe.Native.Shape.displays_own
