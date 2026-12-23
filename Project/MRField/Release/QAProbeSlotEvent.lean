import MRField.Release.QAProbeSlotCover

/-! Actual event in Series.Family.GridData. The copies of the old
flags imply every projected face in the sense of the limiting law. -/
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

def event (u : Vertex (Fin l)) : Set (Records l Γ Λ) :=
  ⋂ H, moved q u (I.erase fr.z) H ⁻¹' MRChecks.Patch.test R.event q fr.a (old fr)

include eq act hu
theorem at_face (j : Slots l) (H : Finset (Fin l)) (hH : H ⊆ support W j) :
    event fr u ≤ᵐ[(θ : Measure (Records l Γ Λ))]
      R.event (MRChecks.Patch.corner (start W fr) (choose q u j) H) := by
  let K := insert fr.o I \ H
  have subH : H ⊆ I.erase fr.z := eq ▸ hH.trans (sub W j)
  have hz : fr.z ∉ H := fun h => (mem_erase.mp (subH h)).1 rfl
  have hk : K ∈ old fr := mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
    mem_sdiff.mpr ⟨mem_insert_of_mem fr.hz,hz⟩⟩
  let C : Doubles (I.erase fr.z) :=
    ⟨H.filter (fun i => bit j i),mem_powerset.mpr ((filter_subset _ _).trans subH)⟩
  let σ := turns q u C.val
  have hc := R.reg.cov σ (directed _ _ _) (fixes fr hu _) (MRChecks.Patch.corner q fr.a K)
  have e : move σ (MRChecks.Patch.corner q fr.a K) =
      MRChecks.Patch.corner (start W fr) (choose q u j) H :=
    moved_corner W fr j eq H
  rw [e] at hc
  filter_upwards [hc] with ω hω
  intro h
  apply Eq.mp hω
  change A.act σ ω ∈ R.event (MRChecks.Patch.corner q fr.a K)
  rw [act σ (directed _ _ _)]
  exact (Set.mem_iInter.mp h C) K hk

theorem covered (j : Slots l) :
    event fr u ≤ᵐ[(θ : Measure (Records l Γ Λ))]
      MRChecks.Patch.all R.event (start W fr) (choose q u j) (support W j) := by
  have all : ∀ᵐ ω ∂(θ : Measure (Records l Γ Λ)), ∀ H : ↥(support W j).powerset,
      ω ∈ event fr u → ω ∈ R.event (MRChecks.Patch.corner (start W fr) (choose q u j) H.val) :=
    ae_all_iff.mpr fun H => at_face W fr eq act hu j _ (mem_powerset.mp H.property)
  filter_upwards [all] with ω h
  exact fun hz S hs => h ⟨S,hs⟩ hz

end QAProbe.Slot
#print axioms QAProbe.Slot.at_face
#print axioms QAProbe.Slot.covered
