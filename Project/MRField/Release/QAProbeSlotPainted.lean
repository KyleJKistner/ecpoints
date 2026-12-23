import MRField.Release.QAProbeSlotKnown
import MRField.Release.QAProbeSlotIndices
import MRField.Release.QAProbeForce

/-! On the three-choice old event, the limiting color is available
at every vertex of every enlarged old box. It can be transferred
together with the seen flags despite their separate alphabets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace QAProbe.Slot
open MRField.Arrays MRField.Phase QAProbe.Record
open MRChecks.Layout MRChecks.Relabel MRChecks.Tags MRChecks.ReadStep
open MRChecks.Predicate MRChecks.Patterns Finset Filter MeasureTheory
open scoped Classical MeasureTheory
variable {p l : ℕ} [Fact p.Prime] {Γ Λ : Type} (W : Plan p l Λ)
    {q u : Vertex (Fin l)} {I : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {E : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R : Cut A q E} (fr : Frame R.aux q I)
    (eq : W.J = I.erase fr.z)
    (act : ∀ σ, Directions σ → ∀ x, A.act σ x = readAfter σ x)
    (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u))

variable (B H : Finset (Fin l)) (subB : B ⊆ W.J)
    (subH : H ⊆ insert fr.o W.J)
variable (ink : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ))

def painted (u : Vertex (Fin l)) : Set (Records l Γ Λ) :=
  ⋂ B : ↥W.J.powerset, ⋂ H : ↥(insert fr.o W.J).powerset,
    ink (MRChecks.Patch.corner (start W fr) (second q u B.val) H.val)

theorem painted_at {ω : Records l Γ Λ} (ok : ω ∈ painted W fr ink u)
    (hB : B ⊆ W.J) (hH : H ⊆ insert fr.o W.J) :
    ω ∈ ink (MRChecks.Patch.corner (start W fr) (second q u B) H) :=
  Set.mem_iInter.mp (Set.mem_iInter.mp ok ⟨B,mem_powerset.mpr hB⟩) ⟨H,mem_powerset.mpr hH⟩

theorem painted_closed (u : Vertex (Fin l)) (cl : ∀ v, IsClopen (ink v)) :
    IsClopen (painted W fr ink u) :=
  isClopen_iInter_of_finite fun _ => isClopen_iInter_of_finite fun _ => cl _

include eq act hu in
theorem painted_ae (sub : ∀ v, R.event v ≤ᵐ[(θ : Measure (Records l Γ Λ))] ink v) :
    event fr u ≤ᵐ[(θ : Measure (Records l Γ Λ))] painted W fr ink u := by
  have h : ∀ᵐ ω ∂(θ : Measure (Records l Γ Λ)), ∀ B : ↥W.J.powerset,
      ∀ H : ↥(insert fr.o W.J).powerset, ω ∈ event fr u →
        ω ∈ ink (MRChecks.Patch.corner (start W fr) (second q u B.val) H.val) :=
    ae_all_iff.mpr fun B => ae_all_iff.mpr fun H =>
      (enlarged_point W fr eq act hu _ _ (mem_powerset.mp B.prop) (mem_powerset.mp H.prop)).trans
        (sub _)
  filter_upwards [h] with ω hω
  exact fun he => Set.mem_iInter.mpr fun B => Set.mem_iInter.mpr fun H => hω B H he

end QAProbe.Slot
#print axioms QAProbe.Slot.painted_at
#print axioms QAProbe.Slot.painted_closed
#print axioms QAProbe.Slot.painted_ae
