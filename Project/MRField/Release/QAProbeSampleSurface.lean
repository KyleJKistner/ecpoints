import MRField.Release.QAProbeSlotData
import MRField.Release.QAProbeForce

/-! The anchor sets required by the single-corner implication are
precisely the faces seen by Surface.admissible. In particular the proof
never looks up the missing upper vertex. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace QAProbe.SampleFace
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

open MRChecks.Patch MRChecks.Surface

def Covers : Prop :=
  ∀ H ⊆ insert fr.o I, ∀ label ∈ seen (flags l Γ Λ) R H, (W.read H label).Nonempty

theorem contains (eq : W.J = I.erase fr.z) (ok : Covers W fr) : Slot.Contains W fr :=
  fun H h => ok H (h.trans (insert_subset_insert _ (by rw [eq]; exact erase_subset _ _)))

variable (K H : Finset (Fin l)) (low : I ⊆ K) (high : K ⊆ insert fr.o I)
    (sub : H ⊆ K) (miss : ∃ i ∈ I, i ∉ H)

include low high miss in
theorem needed : K \ H ∈ need fr := by
  obtain ⟨i,hi,no⟩ := miss
  exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans high),
    i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨low hi,no⟩,hi⟩⟩

theorem switched :
    corner q fr.a (K \ H) = corner (corner q fr.a K) q H := by
  funext i
  by_cases hi : i ∈ H <;> simp [corner,hi]

variable {ω : Records l Γ Λ} (ok : ω ∈ Marked.good fr)
include low high miss ok
include sub in
theorem flag :
    flags l Γ Λ H (corner (corner q fr.a K) q H) fr.a ω ∈ seen (flags l Γ Λ) R H := by
  let s : Face fr := ⟨(K \ H,H),needed fr K H low high miss,sub.trans high,
    Finset.disjoint_left.mpr (fun _ h k => (mem_sdiff.mp h).2 k)⟩
  rw [← switched fr K H]
  exact Set.mem_iInter.mp ok s

theorem point :
    flags l Γ Λ ∅ (corner q fr.a (K \ H)) fr.a ω ∈ seen (flags l Γ Λ) R ∅ := by
  let s : Face fr := ⟨(K \ H,∅),needed fr K H low high miss,empty_subset _,
    Finset.disjoint_empty_right _⟩
  exact Set.mem_iInter.mp ok s

omit low high miss ok in
theorem proper (sub : H ⊂ I) : ∃ i ∈ I, i ∉ H :=
  not_subset.mp sub.2

end QAProbe.SampleFace
#print axioms QAProbe.SampleFace.contains
#print axioms QAProbe.SampleFace.needed
#print axioms QAProbe.SampleFace.switched
#print axioms QAProbe.SampleFace.flag
#print axioms QAProbe.SampleFace.point
#print axioms QAProbe.SampleFace.proper
