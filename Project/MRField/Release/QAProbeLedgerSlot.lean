import MRField.Release.QAProbeLedgerInk

/-! The flags in a three-option record have exactly the lower
anchor and restricted upper alternative of the old box. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 690000
namespace QAProbe.Ledger.Ink
open MRField MRField.Arrays MRField.Phase MRField.Sampling QAProbe.Record
open MRChecks.Layout MRChecks.Relabel MRChecks.Tags MRChecks.ReadStep
open MRChecks.Predicate MRChecks.Patterns Finset MeasureTheory
open scoped Classical MeasureTheory

variable {l colors p : ℕ} {Γ Λ : Type} [Fintype Γ] [Fintype Λ] [Fact p.Prime]
    {X : Fin l → Type} (m₀ : Marking X Γ Λ) (event : (∀ i, X i) → Prop)
    (draws : Options X) (palette : Γ → Fin l → Fin colors) (ink : Γ)
    {q u : Vertex (Fin l)} {I : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {E : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R : Cut A q E} (fr : Frame R.aux q I)

local notation "color" => MRChecks.ArrayLaw.Shape.code (description (L := Λ) palette) ink
local notation "ω" => Rules.record (Marking.rules m₀ event) draws


variable (W : Plan p l Λ)
local notation "Z" => grid₃ draws fr u
local notation "Y" => grid₂ draws fr
local notation "first" => Slot.lowerIndex W fr

variable (B H : Finset (Fin l))
local notation "last" => Slot.upperIndex W fr B
local notation "z₀" => fun i => Z i (first i)
local notation "z₁" => fun i : ↥H => Z (Subtype.val i) (last (Subtype.val i))

theorem slot_flag (sub : H ⊆ insert fr.o W.J) :
    m₀.value H z₀ z₁ = flags l Γ Λ H (Slot.start W fr) (Slot.second q u B) ω := by
  have eq : (fun i => Z i (first i)) = atPoint X (Slot.start W fr) draws :=
    funext fun i => congrArg (draws i) (Slot.index_start W fr u i)
  have eq' : (fun i : ↥H => Z i.val (last i.val)) =
      fun i : ↥H => atPoint X (Slot.second q u B) draws i.val :=
    funext fun i => congrArg (draws i.val) (Slot.index_end W fr u B i.val (sub i.property))
  exact congrArg₂ (m₀.value H) eq eq'

theorem slot_seen (ok : ω ∈ Slot.known W fr u) (hB : B ⊆ W.J) (hH : H ⊆ insert fr.o W.J) :
    m₀.value H z₀ z₁ ∈ seen (flags l Γ Λ) R H := by
  rw [slot_flag m₀ event draws fr W B H hH]
  exact (Slot.known_at W fr B H ok hB hH).1

theorem slot_same (ok : ω ∈ Slot.painted W fr color u) (hB : B ⊆ W.J) (hH : H ⊆ insert fr.o W.J) :
    m₀.paint (fun i => Z i (QAInterp.vertex first last H i)) = m₀.paint z₀ :=
  (slot m₀ event draws palette ink fr W ok B H hB hH).2.trans
    (slot_low m₀ event draws palette ink fr W ok).2.symm

end QAProbe.Ledger.Ink
#print axioms QAProbe.Ledger.Ink.slot_flag
#print axioms QAProbe.Ledger.Ink.slot_seen
#print axioms QAProbe.Ledger.Ink.slot_same
