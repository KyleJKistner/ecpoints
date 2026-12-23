import MRChecks.Observed

/-! Tag each slot by the actual two alternative indices of the grid.
An active slot uses exactly one tag over each direction in its support. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace QAProbe.Slot
open Finset MRChecks.Layout MRChecks.Directions MRChecks.Relabel
open scoped Classical
variable {p l : ℕ} [Fact p.Prime] {Λ : Type} {W : Plan p l Λ}
    (q u : MRChecks.Tags.Vertex (Fin l))

def label (t : Fin l × Bool) : Tag (Fin l) :=
  (t.1,if t.2 then u t.1 else q t.1)

def tags (j : Slots l) : Finset (Tag (Fin l)) := j.image (label q u)

theorem label_injective (ne : ∀ i, q i ≠ u i) : Function.Injective (label q u) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have e : i = j := congrArg Prod.fst h
  subst j
  cases b <;> cases c <;> simp_all [label,Ne.symm (ne i)]

theorem injective (ne : ∀ i, q i ≠ u i) : Function.Injective (tags q u) := by
  intro j k h
  ext x
  have e : label q u x ∈ tags q u j ↔ label q u x ∈ tags q u k := by rw [h]
  have mem (s : Slots l) : label q u x ∈ tags q u s ↔ x ∈ s := by
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact label_injective q u ne he ▸ hy
    exact fun hx => mem_image_of_mem _ hx
  rwa [mem,mem] at e

def bit (j : Slots l) (i : Fin l) : Bool := decide ((i,true) ∈ j)
def selected (j : Slots l) (i : Fin l) := label q u (i,bit j i)

theorem bit_eq {j : Slots l} (act : active W j) {i : Fin l} {b : Bool} (h : (i,b) ∈ j) :
    bit j i = b := by
  obtain ⟨c,H,hH,rfl⟩ := act
  have hi : i ∈ H := by
    obtain ⟨t,ht,he⟩ := mem_image.mp h
    have hj : t.val = i := congrArg Prod.fst he
    exact hj ▸ (mem_filter.mp ht).2
  let t : ↥W.s.cells := ⟨i,hH hi⟩
  have he : c t = b := ((MRChecks.Directions.mem c H t b).mp h).2
  have iff : (i,true) ∈ cut c H ↔ b = true :=
    (MRChecks.Directions.mem c H t true).trans ((and_iff_right hi).trans (by rw [he]))
  cases b <;> simp [bit,iff]

theorem fst_eq (j : Slots l) : (tags q u j).image Prod.fst = j.image Prod.fst := by
  rw [tags,image_image]
  rfl

theorem tag_eq {j : Slots l} (act : active W j) {t : Tag (Fin l)} (h : t ∈ tags q u j) :
    selected q u j t.1 = t := by
  obtain ⟨⟨i,b⟩,hi,rfl⟩ := mem_image.mp h
  change label q u (i,bit j i) = label q u (i,b)
  rw [bit_eq act hi]

theorem selected_mem {j : Slots l} (act : active W j) {i : Fin l}
    (hi : i ∈ j.image Prod.fst) : selected q u j i ∈ tags q u j := by
  rw [← fst_eq q u] at hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  rwa [tag_eq q u act ht]

theorem nodup {j : Slots l} (act : active W j) :
    ((tags q u j).toList.map Prod.fst).Nodup := by
  refine (tags q u j).nodup_toList.map_on ?_
  intro x hx y hy e
  exact (tag_eq q u act (mem_toList.mp hx)).symm.trans
    ((congrArg (selected q u j) e).trans (tag_eq q u act (mem_toList.mp hy)))

end QAProbe.Slot
#print axioms QAProbe.Slot.label_injective
#print axioms QAProbe.Slot.injective
#print axioms QAProbe.Slot.bit_eq
#print axioms QAProbe.Slot.fst_eq
#print axioms QAProbe.Slot.tag_eq
#print axioms QAProbe.Slot.selected_mem
#print axioms QAProbe.Slot.nodup
