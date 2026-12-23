import MRField.Release.QAProbeLedgerRead
import MRField.Release.QAProbeGuardMoved
import MRField.Release.QAProbeLedgerCopies
import MRField.Release.QAProbeSlotOption

/-! Values on a moved face from actual registered flags. Old reports
certify all copied boxes. Integral reanchoring then certifies the moved
box itself, so the reverse decoding uses only the two score depths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200
namespace QAProbe.Ledger
open MRField MRField.Sampling MRField.Phase QAInterp MRField.ChangeLattice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical
open QAProbe.Native QAProbe.Panel MRChecks.Power
attribute [local instance 5000] pieceAdd pieceModule

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event) {Λ : Type} {W : Plan p l Λ}

local notation "π" => Coeff.pi p t
open MRField.Sampling.Series.Window
variable {I : Type} {q n B : ℕ} (P : I → Bool → QADuality.Piece A p t)
    {w : I} (d : trials P l q n B w) (T : d.Test p)
open MRChecks.Relabel MRField.Arrays QAProbe.Record QAProbe.ReadingPlan
open MRChecks.Tags MRChecks.ReadStep MRChecks.Predicate MRChecks.Patterns MeasureTheory
open scoped MeasureTheory

variable {Γ : Type} {q₀ : MRChecks.Tags.Vertex (Fin l)} {I₀ : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ (Alphabet P q n))}
    {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ (Alphabet P q n)))}
    {E' : MRChecks.Predicate.Family (Fin l) (Records l Γ (Alphabet P q n))}
    {R : MRChecks.Patterns.Cut A' q₀ E'} (fr : Frame R.aux q₀ I₀)
    (view : d.View) (u : MRChecks.Tags.Vertex (Fin l)) (j : Slots l)
    (names : Slot.Names (Slot.data fr (view.plan T) u)
        (Slot.moving fr (view.plan T) u j) → Tag (Fin l))
    (v a₀ : MRChecks.Tags.Vertex (Fin l))
    (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (paint : (∀ i, decorated F hn M i) → Γ)
    (test : ℕ → List (Sigma (decorated F hn M)) → Bool)
    (event₀ : (∀ i, decorated F hn M i) → Prop)
    (draws : Options (decorated F hn M))
local notation "strip" => fun i => F.unmark hn i (Catalogue.marks F (M i))
local notation "mark" => register P (fun z => F.χ (plain F strip z)) paint test m B q n
local notation "ω" => Rules.record (Marking.rules mark event₀) draws
open MRChecks.Differences MRChecks.Replacement
local notation "D₀" => modules P l q n w
local notation "W₀" => view.plan T
local notation "D" => design F P d T view
local notation "L" => Slot.data fr W₀ u
local notation "Y" => Slot.moving fr W₀ u j
local notation "h₀" => MRChecks.Layout.support W₀ j
local notation "H" => j.image Prod.fst
local notation "x₀" => upper F hn M (Slot.root W₀ fr u j names v) draws
local notation "b₀" => Slot.changes W₀ fr u j names v a₀ F hn M draws
local notation "N" => Slot.node q₀ u x₀ b₀ j
local notation "G" => Slot.copies q₀ u x₀ b₀
local notation "A₀" => upper F hn M v draws
local notation "A₁" => upper F hn M a₀ draws
local notation "v₀" => atPoint (decorated F hn M) v draws
local notation "v₁" => atPoint (decorated F hn M) a₀ draws
variable (code : Question (view.plan T) ↪ ℕ) (Z : Observation (view.plan T))

theorem moved_read (act : active W₀ j) (left : MRChecks.Scored.depth (D₀).left d.T)
    (right : MRChecks.Scored.depth (D₀).right d.T)
    (all : ∀ z, admissible F P d T view (G z) ∧ (D).span (G z) = Z)
    (y : Value W₀) (hy : y ∈ T.read H (flags l Γ (Alphabet P q n) H v a₀ ω)) :
    Nonempty (MRChecks.Replacement.Raw (Slot.tags q₀ u) Z j y) := by
  have up := Slot.top W₀ fr u j names v a₀ F hn M draws act
  have low := Slot.bottom W₀ fr u j names v a₀ F hn M draws act
  have fit := moved_fit F P d T view q₀ u x₀ b₀ j act (fun z _ => (all z).1)
  rw [low] at fit
  have recov := recovered F P d T strip paint test H v₀ v₁
    ⟨fit.1.agree _ up,fit.2.agree _ up⟩ left right
  exact Slot.raw_of_range W₀ fr u j names v a₀ F hn M draws D mark event₀ Z act recov
    (fun g => raw F P d T view q₀ u x₀ b₀ j act (fun z _ => (all z).1) g Z
      (fun z _ => (all z).2.le)) y hy

theorem at_test (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u))
    (stored : Stores code ((D).poll hn M (admissible F P d T view)) mark)
    (ok : ω ∈ MRChecks.Patch.all (Slot.test code L Y names Z) v a₀ h₀)
    (act : active W₀ j) (left : MRChecks.Scored.depth (D₀).left d.T)
    (right : MRChecks.Scored.depth (D₀).right d.T)
    (y : Value W₀) (hy : y ∈ MRChecks.Layout.values W₀ j (flags l Γ (Alphabet P q n) h₀ v a₀ ω)) :
    Nonempty (MRChecks.Replacement.Raw (Slot.tags q₀ u) Z j y) :=
  Slot.guard_values W₀ fr u j names v a₀ F hn M draws D (admissible F P d T view)
    code mark event₀ Z act hu stored ok
    (moved_read F P d T fr view u j names v a₀ hn M paint test event₀ draws Z act left right) y hy

end QAProbe.Ledger
#print axioms QAProbe.Ledger.moved_read
#print axioms QAProbe.Ledger.at_test
