import MRField.Release.QAProbeSlotCopies

/-! The marked old event supplies the face flags on the enlarged
old boxes, including the extra direction o. The distinguished z is
held fixed. Every vertex of each subbox supplies a singleton flag. -/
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

def second (q u : Vertex (Fin l)) (B : Finset (Fin l)) : Vertex (Fin l) :=
  fun i => if i ∈ B then u i else q i

def graph (B : Finset (Fin l)) : Slots l := B.image (fun i => (i,true))

theorem graph_bit (i : Fin l) : bit (graph B) i = true ↔ i ∈ B := by
  simp [bit,graph]

theorem graph_choose : choose q u (graph B) = second q u B := by
  funext i
  simp only [choose,second,graph_bit B]

local notation "Y" => start W fr
local notation "Z" => second q u B
local notation "U" => insert fr.o W.J

include eq act hu subB subH
theorem enlarged_point : event fr u ≤ᵐ[(θ : Measure (Records l Γ Λ))]
    R.event (MRChecks.Patch.corner Y Z H) := by
  have hz : fr.z ∉ H := by
    intro h
    rcases mem_insert.mp (subH h) with e | mem
    · exact fr.ho (e ▸ fr.hz)
    rw [eq] at mem
    exact (mem_erase.mp mem).1 rfl
  let K := insert fr.o I \ H
  have hk : K ∈ old fr := mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
    mem_sdiff.mpr ⟨mem_insert_of_mem fr.hz,hz⟩⟩
  have sub : H.filter (fun i => bit (graph B) i) ⊆ I.erase fr.z := by
    intro i hi
    rw [← eq]
    exact subB ((graph_bit B i).mp (mem_filter.mp hi).2)
  let C : Doubles (I.erase fr.z) :=
    ⟨H.filter (fun i => bit (graph B) i),mem_powerset.mpr sub⟩
  let σ := turns q u C.val
  have hc := R.reg.cov σ (directed _ _ _) (fixes fr hu _) (MRChecks.Patch.corner q fr.a K)
  have e : move σ (MRChecks.Patch.corner q fr.a K) = MRChecks.Patch.corner Y Z H := by
    rw [← graph_choose B]
    exact moved_corner W fr (graph B) eq H
  rw [e] at hc
  filter_upwards [hc] with ω hω
  intro h
  apply Eq.mp hω
  change A.act σ ω ∈ R.event (MRChecks.Patch.corner q fr.a K)
  rw [act σ (directed _ _ _)]
  exact (Set.mem_iInter.mp h C) K hk

omit eq act subB in
theorem enlarged_clean : Clean R.aux H Y Z := by
  constructor
  · intro i
    unfold start QAProbe.Record.base
    split
    · exact fr.ha i
    exact fr.hx i
  intro i hi
  have mem : i ∈ W.J ∨ i = fr.z ∨ i = fr.o := by
    rcases mem_insert.mp (subH hi) with h|h
    · exact .inr (.inr h)
    exact .inl h
  rw [start,QAProbe.Record.base,ite_eq_left mem,second]
  split
  · exact fresh fr hu i
  exact ⟨fr.hx i,(fr.diff i).symm⟩

theorem enlarged_all : event fr u ≤ᵐ[(θ : Measure (Records l Γ Λ))] MRChecks.Patch.all R.event Y Z H := by
  have all : ∀ᵐ ω ∂(θ : Measure (Records l Γ Λ)), ∀ K : ↥H.powerset,
      ω ∈ event fr u → ω ∈ R.event (MRChecks.Patch.corner Y Z K.val) :=
    ae_all_iff.mpr fun K => enlarged_point W fr eq act hu B K.val subB
      ((mem_powerset.mp K.prop).trans subH)
  filter_upwards [all] with ω h
  exact fun hx K hk => h ⟨K,hk⟩ hx

variable [Finite Λ]
theorem enlarged_flags : ∀ᵐ ω ∂(θ : Measure (Records l Γ Λ)), ω ∈ event fr u →
    flags l Γ Λ H Y Z ω ∈ seen (flags l Γ Λ) R H ∧
    flags l Γ Λ ∅ (MRChecks.Patch.corner Y Z H) Z ω ∈ seen (flags l Γ Λ) R ∅ := by
  let C := enlarged_clean W fr hu B H subH
  have c : Clean R.aux ∅ (MRChecks.Patch.corner Y Z H) Z := by
    refine ⟨fun i => ?_, fun i h => (notMem_empty i h).elim⟩
    rw [MRChecks.Patch.corner]
    split
    next h => exact (C.2 i h).1
    exact C.1 i
  filter_upwards [enlarged_all W fr eq act hu B H subB subH,
    recorded (flags l Γ Λ) R C,recorded (flags l Γ Λ) R c] with ω h h₁ h₂
  intro ev
  refine ⟨h₁ (h ev),h₂ ?_⟩
  rw [MRChecks.Patch.empty]
  exact h ev H (mem_powerset.mpr (Finset.Subset.refl _))

end QAProbe.Slot
#print axioms QAProbe.Slot.graph_bit
#print axioms QAProbe.Slot.graph_choose
#print axioms QAProbe.Slot.enlarged_point
#print axioms QAProbe.Slot.enlarged_clean
#print axioms QAProbe.Slot.enlarged_all
#print axioms QAProbe.Slot.enlarged_flags
