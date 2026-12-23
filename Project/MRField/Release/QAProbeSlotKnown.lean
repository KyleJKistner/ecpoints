import MRField.Release.QAProbeSlotEnlarged

/-! A clopen set of all the enlarged old flags before passage to the
limit. It includes the singleton vertex records, where the painted
label and allowed local tests may be encoded. -/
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

def known (u : Vertex (Fin l)) : Set (Records l Γ Λ) :=
  ⋂ B : ↥W.J.powerset, ⋂ H : ↥(insert fr.o W.J).powerset,
    {ω | flags l Γ Λ H.val (start W fr) (second q u B.val) ω ∈
      seen (flags l Γ Λ) R H.val} ∩
    {ω | flags l Γ Λ ∅ (MRChecks.Patch.corner (start W fr) (second q u B.val) H.val)
      (second q u B.val) ω ∈ seen (flags l Γ Λ) R ∅}

theorem known_at {ω : Records l Γ Λ} (ok : ω ∈ known W fr u)
    (hB : B ⊆ W.J) (hH : H ⊆ insert fr.o W.J) :
    flags l Γ Λ H (start W fr) (second q u B) ω ∈ seen (flags l Γ Λ) R H ∧
    flags l Γ Λ ∅ (MRChecks.Patch.corner (start W fr) (second q u B) H)
      (second q u B) ω ∈ seen (flags l Γ Λ) R ∅ :=
  Set.mem_iInter.mp (Set.mem_iInter.mp ok ⟨B,mem_powerset.mpr hB⟩) ⟨H,mem_powerset.mpr hH⟩

variable [Finite Λ]

theorem known_closed (u : Vertex (Fin l)) : IsClopen (known W fr u) := by
  apply isClopen_iInter_of_finite
  intro B
  apply isClopen_iInter_of_finite
  intro H
  exact (MRChecks.Surface.clopen_flag _ (flags_clopen _ _ _) _).inter
    (MRChecks.Surface.clopen_flag _ (flags_clopen _ _ _) _)

include eq act hu in
theorem known_ae : event fr u ≤ᵐ[(θ : Measure (Records l Γ Λ))] known W fr u := by
  have h : ∀ᵐ ω ∂(θ : Measure (Records l Γ Λ)), ∀ B : ↥W.J.powerset,
      ∀ H : ↥(insert fr.o W.J).powerset, ω ∈ event fr u →
        flags l Γ Λ H.val (start W fr) (second q u B.val) ω ∈ seen (flags l Γ Λ) R H.val ∧
        flags l Γ Λ ∅ (MRChecks.Patch.corner (start W fr) (second q u B.val) H.val)
          (second q u B.val) ω ∈ seen (flags l Γ Λ) R ∅ :=
    ae_all_iff.mpr fun B => ae_all_iff.mpr fun H =>
      enlarged_flags W fr eq act hu _ _ (mem_powerset.mp B.prop) (mem_powerset.mp H.prop)
  filter_upwards [h] with ω hω
  exact fun he => Set.mem_iInter.mpr fun B => Set.mem_iInter.mpr fun H => hω B H he

end QAProbe.Slot
#print axioms QAProbe.Slot.known_at
#print axioms QAProbe.Slot.known_closed
#print axioms QAProbe.Slot.known_ae
