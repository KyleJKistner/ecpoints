import MRField.Release.QAProbeSlotTags
import MRField.Release.QAProbeAcceptance
import MRField.PhaseMiss

/-! Every face of the doubled old grid is present on the event used
by the marked step. Relabeling uses exactly the fresh alternatives
in the face, and fixes the auxiliary names. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace QAProbe.Slot
open MRField.Arrays MRField.Phase QAProbe.Record
open MRChecks.Layout MRChecks.Relabel MRChecks.Tags MRChecks.ReadStep
open MRChecks.Predicate MRChecks.Patterns Finset Filter MeasureTheory
open scoped Classical MeasureTheory
variable {p l : ℕ} [Fact p.Prime] {Γ Λ : Type} (W : Plan p l Λ)
    {q : Vertex (Fin l)} {U : Finset (Tag (Fin l))} {I : Finset (Fin l)}
    (fr : Frame U q I) (u : Vertex (Fin l)) (j : Slots l)

def choose (q u : Vertex (Fin l)) (j : Slots l) (i : Fin l) :=
  if bit j i then u i else q i

theorem sub : support W j ⊆ W.J := by
  by_cases h : active W j
  · obtain ⟨c,S,hS,rfl⟩ := h
    rw [projected _ _ hS]
    exact hS.trans sdiff_subset
  rw [support,ite_eq_right h]
  exact empty_subset _

abbrev start := QAProbe.Record.base W.J fr.z fr.o q fr.a

theorem names : used (face (support W j) (start W fr) (choose q u j)) ⊆
    mask (oldTags W.J fr.z fr.o q fr.a u) := by
  rintro ⟨i,n⟩ h
  rcases mem_union.mp h with h | h
  · obtain rfl := (member _ _ _).mp h
    exact (mem_mask _ _ _).mpr ⟨0,rfl⟩
  obtain ⟨k,hk,e⟩ := mem_image.mp h
  have f : k = i := congrArg Prod.fst e
  subst k
  have e' : choose q u j i = n := congrArg Prod.snd e
  subst n
  apply (mem_mask _ _ _).mpr
  by_cases b : bit j i
  · exact ⟨2,by simp [oldTags,alt,choose,b,sub W j hk]⟩
  exact ⟨1,by simp [oldTags,alt,choose,b,sub W j hk]⟩

variable {u} (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u))
include hu

theorem fresh (i : Fin l) : (i,u i) ∉ U ∧ fr.a i ≠ u i := by
  have no : (i,u i) ∉ keep fr := fun h => disjoint_left.mp hu h ((member _ _ _).mpr rfl)
  refine ⟨fun h => no (mem_union_left _ (mem_union_left _ h)),?_⟩
  exact fun e => no (mem_union_left _ (mem_union_right _ ((member _ _ _).mpr e.symm)))

theorem clean : Clean U (support W j) (start W fr) (choose q u j) := by
  constructor
  · intro i
    unfold start QAProbe.Record.base
    split
    · exact fr.ha i
    exact fr.hx i
  intro i hi
  rw [start,QAProbe.Record.base,ite_eq_left (.inl (sub W j hi))]
  unfold choose
  split
  · exact fresh fr hu i
  exact ⟨fr.hx i,(fr.diff i).symm⟩

theorem fixes (H : Finset (Fin l)) : Fixes (turns q u H) U := by
  rintro ⟨i,n⟩ hn
  have n₁ : n ≠ q i := by rintro rfl; exact fr.hx i hn
  have n₂ : n ≠ u i := by rintro rfl; exact (fresh fr hu i).1 hn
  by_cases hi : i ∈ H <;> simp [turns,hi,Equiv.swap_apply_of_ne_of_ne n₁ n₂]

omit hu in
theorem moved_corner (eq : W.J = I.erase fr.z) (H : Finset (Fin l)) :
    move (turns q u (H.filter (fun i => bit j i)))
        (MRChecks.Patch.corner q fr.a (insert fr.o I \ H)) =
      MRChecks.Patch.corner (start W fr) (choose q u j) H := by
  funext i
  by_cases hi : i ∈ H
  · by_cases hb : bit j i <;> simp [move,turns,MRChecks.Patch.corner,hi,choose,hb]
  have he : i ∈ W.J ∨ i = fr.z ∨ i = fr.o ↔ i = fr.o ∨ i ∈ I := by
    rw [eq,mem_erase]
    have hz := fr.hz
    by_cases e : i = fr.z
    · subst i; simp [hz]
    simp [e,or_comm]
  simp [move,turns,MRChecks.Patch.corner,start,QAProbe.Record.base,hi,he]

end QAProbe.Slot
#print axioms QAProbe.Slot.sub
#print axioms QAProbe.Slot.names
#print axioms QAProbe.Slot.fresh
#print axioms QAProbe.Slot.clean
#print axioms QAProbe.Slot.fixes
#print axioms QAProbe.Slot.moved_corner
