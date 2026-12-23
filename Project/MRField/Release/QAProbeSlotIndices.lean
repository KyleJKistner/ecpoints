import MRField.Release.QAProbeSlotEnlarged
import MRField.Release.QAProbeEndpoints

/-! Three marked alternatives suffice. At z take the old anchor in
both columns. At o use the displayed alternative for the enlargement.
These indices use no assumptions on the arithmetic draws. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace QAProbe.Slot
open MRField.Arrays MRField.Phase QAProbe.Record
open MRChecks.Layout MRChecks.Relabel MRChecks.Tags MRChecks.ReadStep
open MRChecks.Predicate MRChecks.Patterns Finset Filter MeasureTheory
open scoped Classical MeasureTheory
variable {p l : ℕ} [Fact p.Prime] {Λ : Type} (W : Plan p l Λ)
    {q : Vertex (Fin l)} {I : Finset (Fin l)} {U : Finset (Tag (Fin l))}
    (fr : Frame U q I) (u : Vertex (Fin l)) (B : Finset (Fin l))

def indices (i : Fin l) : Fin 3 → ℕ := ![fr.a i,q i,u i]

theorem indices_injective (ne : ∀ i, q i ≠ u i)
    (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u)) (i : Fin l) :
    Function.Injective (indices fr u i) := by
  have h₁ := fr.diff i
  have h₂ := (fresh fr hu i).2
  have h₃ := ne i
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · exact (h₁ h.symm).elim
  · exact (h₂ h).elim
  · exact (h₁ h).elim
  · rfl
  · exact (h₃ h).elim
  · exact (h₂ h.symm).elim
  · exact (h₃ h.symm).elim
  rfl

def lowerIndex (i : Fin l) : Fin 3 :=
  if i ∈ W.J ∨ i = fr.z ∨ i = fr.o then 0 else 1

def upperIndex (i : Fin l) : Fin 3 :=
  if i ∈ insert fr.o W.J then (if i ∈ B then 2 else 1) else lowerIndex W fr i

theorem index_start (i : Fin l) :
    indices fr u i (lowerIndex W fr i) = start W fr i := by
  unfold lowerIndex start QAProbe.Record.base
  split <;> rfl

theorem index_end (i : Fin l) (hi : i ∈ insert fr.o W.J) :
    indices fr u i (upperIndex W fr B i) = second q u B i := by
  rw [upperIndex,ite_eq_left hi,second]
  split <;> rfl

theorem index_z (out : fr.z ∉ W.J) : upperIndex W fr B fr.z = lowerIndex W fr fr.z := by
  have ne : fr.z ≠ fr.o := fun e => fr.ho (e ▸ fr.hz)
  rw [upperIndex,ite_eq_right (by simp [ne,out])]

theorem index_o : upperIndex W fr B fr.o ≠ lowerIndex W fr fr.o := by
  simp only [upperIndex,mem_insert_self,ite_true,lowerIndex,or_true]
  split <;> decide

theorem index_corner (H : Finset (Fin l)) (subH : H ⊆ insert fr.o W.J) (i : Fin l) :
    indices fr u i (QAInterp.vertex (lowerIndex W fr) (upperIndex W fr B) H i) =
      MRChecks.Patch.corner (start W fr) (second q u B) H i := by
  rw [QAInterp.vertex,MRChecks.Patch.corner]
  split
  next h => exact index_end W fr u B i (subH h)
  exact index_start W fr u i

theorem listed (b : Fin 3) (i : Fin l) :
    ∃ a, oldTags W.J fr.z fr.o q fr.a u b i = indices fr u i a := by
  have first := index_start W fr u i
  fin_cases b
  · exact ⟨_,first.symm⟩
  · by_cases hi : i ∈ W.J
    · exact ⟨1,by simp [oldTags,alt,hi,indices]⟩
    exact ⟨lowerIndex W fr i,by rw [first];simp [oldTags,alt,hi,start]⟩
  by_cases hi : i ∈ W.J
  · exact ⟨2,by simp [oldTags,alt,hi,indices]⟩
  exact ⟨lowerIndex W fr i,by rw [first];simp [oldTags,alt,hi,start]⟩

theorem on_J (b : Fin 3) (i : Fin l) (hi : i ∈ W.J) :
    oldTags W.J fr.z fr.o q fr.a u b i = indices fr u i b := by
  fin_cases b <;> simp [oldTags,alt,QAProbe.Record.base,hi,indices]

def switches (d : Boxes W) : Finset (Fin l) :=
  W.J.filter fun i =>
    if hp : i ∈ W.s.pads then d.1 ⟨i,hp⟩
    else if hc : i ∈ W.s.cells then d.2 ⟨i,hc⟩ else false

theorem switches_sub (d : Boxes W) : switches W d ⊆ W.J := filter_subset _ _

end QAProbe.Slot
#print axioms QAProbe.Slot.indices_injective
#print axioms QAProbe.Slot.index_start
#print axioms QAProbe.Slot.index_end
#print axioms QAProbe.Slot.index_z
#print axioms QAProbe.Slot.index_o
#print axioms QAProbe.Slot.index_corner
#print axioms QAProbe.Slot.listed
#print axioms QAProbe.Slot.on_J
#print axioms QAProbe.Slot.switches_sub
