import MRField.Release.QAProbeSlotPainted
import MRField.Release.QAProbePainted
import MRField.Release.QAProbeSampleMatrix

/-! Arithmetic consequences of the selected vertex color on the
two actual finite stencils. In particular the event itself holds
wherever a color is specified. -/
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

theorem point (x : Vertex (Fin l)) (hx : ω ∈ color x) :
    event (atPoint X x draws) ∧ m₀.paint (atPoint X x draws) = ink := by
  change (if event (atPoint X x draws) then some (m₀.paint (atPoint X x draws)) else none) =
    some ink at hx
  split at hx
  · exact ⟨by assumption,Option.some.inj hx⟩
  contradiction

variable (W : Plan p l Λ)
abbrev grid₃ (u : Vertex (Fin l)) : Uniform.Grid X 3 :=
  fun i a => draws i (Slot.indices fr u i a)
abbrev grid₂ : Uniform.Grid X 2 := fun i a => draws i (Marked.pair fr i a)
local notation "Z" => grid₃ draws fr u
local notation "Y" => grid₂ draws fr
local notation "first" => Slot.lowerIndex W fr

theorem slot (ok : ω ∈ Slot.painted W fr color u)
    (B H : Finset (Fin l)) (hB : B ⊆ W.J) (hH : H ⊆ insert fr.o W.J) :
    let z := fun i => Z i (QAInterp.vertex first (Slot.upperIndex W fr B) H i)
    event z ∧ m₀.paint z = ink := by
  have h := point m₀ event draws palette ink _ (Slot.painted_at W fr B H color ok hB hH)
  have e : (fun i => Z i (QAInterp.vertex first (Slot.upperIndex W fr B) H i)) =
      atPoint X (MRChecks.Patch.corner (Slot.start W fr) (Slot.second q u B) H) draws :=
    funext fun i => congrArg (draws i) (Slot.index_corner W fr u B H hH i)
  dsimp only
  rw [e]
  exact h

theorem slot_low (ok : ω ∈ Slot.painted W fr color u) :
    event (fun i => Z i (first i)) ∧ m₀.paint (fun i => Z i (first i)) = ink := by
  have h := slot m₀ event draws palette ink fr W ok ∅ ∅ (empty_subset _) (empty_subset _)
  simpa only [QAInterp.vertex,notMem_empty,ite_false] using h

theorem binary (ok : ω ∈ Marked.painted fr color) (K H : Finset (Fin l))
    (low : I ⊆ K) (high : K ⊆ insert fr.o I) (miss : ∃ i ∈ I, i ∉ H) :
    let z := fun i => Y i (QAInterp.vertex (SampleFace.first K) (SampleFace.last (l := l)) H i)
    event z ∧ m₀.paint z = ink := by
  have h := point m₀ event draws palette ink _ (ok (K \ H) (SampleFace.needed fr K H low high miss))
  have e : (fun i => Y i (QAInterp.vertex (SampleFace.first K) (SampleFace.last (l := l)) H i)) =
      atPoint X (MRChecks.Patch.corner q fr.a (K \ H)) draws := by
    funext i
    by_cases hi : i ∈ H <;> by_cases hk : i ∈ K <;>
      simp [grid₂,QAInterp.vertex,SampleFace.first,SampleFace.last,Marked.pair,
        atPoint,MRChecks.Patch.corner,hi,hk]
  dsimp only
  rw [e]
  exact h

end QAProbe.Ledger.Ink
#print axioms QAProbe.Ledger.Ink.point
#print axioms QAProbe.Ledger.Ink.slot
#print axioms QAProbe.Ledger.Ink.slot_low
#print axioms QAProbe.Ledger.Ink.binary
