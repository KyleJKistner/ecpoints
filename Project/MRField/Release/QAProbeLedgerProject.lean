import MRField.Release.QAProbeLedgerRead
import MRField.Release.QAProbeGuardProject
import MRField.Release.QAProbeSlotProject

/-! Every coordinate of the stored joint span lies in the span
of the actual flag. Use the guard on that very slot, without any
assumption about decoding a flag outside the fitted locus. -/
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
    (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (paint : (∀ i, decorated F hn M i) → Γ)
    (test : ℕ → List (Sigma (decorated F hn M)) → Bool)
    (event₀ : (∀ i, decorated F hn M i) → Prop)
    (draws : Options (decorated F hn M))
local notation "strip" => fun i => F.unmark hn i (Catalogue.marks F (M i))
local notation "mark" => register P (fun z => F.χ (plain F strip z)) paint test m B q n
local notation "ω" => Rules.record (Marking.rules mark event₀) draws
local notation "W₀" => view.plan T
local notation "D" => design F P d T view
local notation "L" => Slot.data fr (view.plan T) u
local notation "cols" => forget F hn M (get L draws)
local notation "H" => j.image Prod.fst
local notation "read₀" => flags l Γ (Alphabet P q n) (MRChecks.Layout.support (view.plan T) j)
    (Slot.start (view.plan T) fr) (Slot.choose q₀ u j) ω
local notation "a₀" => atPoint (decorated F hn M) (Slot.start (view.plan T) fr) draws
local notation "a₁" => atPoint (decorated F hn M) (Slot.choose q₀ u j) draws

theorem hit (act : active W₀ j) (ok : admissible F P d T view cols) (g : GK (Arch.number k)) :
    entry F P d T (plain F strip a₀) (plain F strip a₁) g H ∈
      T.read H (flags l Γ (Alphabet P q n) H (Slot.start W₀ fr) (Slot.choose q₀ u j) ω) := by
  have hc := Slot.alt_choice W₀ fr u j F hn M draws act
  exact inside F P d T strip paint test H a₀ a₁
    ⟨(ok j act).1.agree _ hc,(ok j act).2.agree _ hc⟩ g

variable (code : Question (view.plan T) ↪ ℕ)

theorem project (stored : Stores code ((D).poll hn M (admissible F P d T view)) mark)
    (Z : Observation W₀) (hz : Slot.read fr code u ω = some Z)
    (y : MRChecks.Layout.Vector W₀) (hy : y ∈ Z) :
    y j ∈ Submodule.span (ZMod p) (MRChecks.Layout.values W₀ j read₀) :=
  Slot.guard_project W₀ fr u j F D (admissible F P d T view) hn M code mark event₀ draws
    (hit F P d T fr view u j hn M paint test event₀ draws) stored Z hz y hy

end QAProbe.Ledger
#print axioms QAProbe.Ledger.hit
#print axioms QAProbe.Ledger.project
