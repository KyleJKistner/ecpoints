import MRField.Release.QAProbeRecords
import MRField.MeshLocal
import MRChecks.ReadStep

/-! The phase uses the old box at the two anchors z and o. A second
alternative is substituted only on J. The old test and phase therefore
miss their respective fresh indices exactly as required by StepData. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace QAProbe.Record
open MRField.Arrays MRField.Phase MRChecks.Tags MRChecks.Relabel
open MRChecks.ReadStep MRChecks.Predicate Finset
open scoped Classical
variable {l : ℕ} {X : Fin l → Type}
    (J : Finset (Fin l)) (z o : Fin l) (q a u : Vertex (Fin l))

def base (i : Fin l) := if i ∈ J ∨ i = z ∨ i = o then a i else q i

def alt (x : Vertex (Fin l)) (i : Fin l) := if i ∈ J then x i else base J z o q a i

def phaseTags : Tags l :=
  ![base J z o q a, alt J z o q a q, Function.update (base J z o q a) z (q z)]

def oldTags : Tags l :=
  ![base J z o q a, alt J z o q a q, alt J z o q a u]

theorem fresh_mem : (z,q z) ∈ mask (phaseTags J z o q a) :=
  (mem_mask _ _ _).mpr ⟨2,by simp [phaseTags]⟩

theorem anchor_mem : (z,a z) ∈ mask (phaseTags J z o q a) :=
  (mem_mask _ _ _).mpr ⟨0,by simp [phaseTags,base]⟩

theorem misses_o (out : o ∉ J) (ne : z ≠ o) (diff : q o ≠ a o) :
    (o,q o) ∉ mask (phaseTags J z o q a) := by
  intro hm
  obtain ⟨d,hd⟩ := (mem_mask _ _ _).mp hm
  apply diff
  symm
  fin_cases d <;> simpa [phaseTags,base,alt,out,ne.symm] using hd

theorem misses_z (out : z ∉ J) (diff : q z ≠ a z) :
    (z,q z) ∉ mask (oldTags J z o q a u) := by
  intro hm
  obtain ⟨d,hd⟩ := (mem_mask _ _ _).mp hm
  apply diff
  symm
  fin_cases d <;> simpa [oldTags,base,alt,out] using hd

theorem depends (out : z ∉ J) (diff : q z ≠ a z) (v w : Options X)
    (he : Coincide ((mask (phaseTags J z o q a)).erase (z,q z)) v w) :
    get (phaseTags J z o q a) v 0 = get (phaseTags J z o q a) w 0 ∧
    get (phaseTags J z o q a) v 1 = get (phaseTags J z o q a) w 1 := by
  have e (d : Fin 3) (hd : phaseTags J z o q a d z = a z) :
      get (phaseTags J z o q a) v d = get (phaseTags J z o q a) w d := by
    funext i
    apply he
    refine mem_erase.mpr ⟨?_,(mem_mask _ _ _).mpr ⟨d,rfl⟩⟩
    intro h
    obtain ⟨rfl,eq⟩ := Prod.mk.inj h
    exact diff (eq.symm.trans hd)
  exact ⟨e 0 (by simp [phaseTags,base]),e 1 (by simp [phaseTags,alt,base,out])⟩

variable {J z o q a u} {H : Finset (Fin l)}

theorem swap_base (v : Options X) (sub : H ⊆ J)
    (ha : ∀ i, q i ≠ a i) (hu : ∀ i, a i ≠ u i) :
    get (phaseTags J z o q a) (permute X (turns q u H) v) 0 =
    get (oldTags J z o q a u) v 0 := by
  funext i
  change v i (turns q u H (i,base J z o q a i)).2 = v i (base J z o q a i)
  by_cases hi : i ∈ H
  · simp [turns,base,hi,sub hi,Equiv.swap_apply_of_ne_of_ne (ha i).symm (hu i)]
  simp [turns,hi]

theorem swap_alt (v : Options X) (sub : H ⊆ J) (i : Fin l) :
    get (phaseTags J z o q a) (permute X (turns q u H) v) 1 i =
      if i ∈ H then get (oldTags J z o q a u) v 2 i else get (oldTags J z o q a u) v 1 i := by
  by_cases hi : i ∈ H
  · simp [get,permute,turns,phaseTags,oldTags,alt,hi,sub hi]
  simp [get,permute,turns,phaseTags,oldTags,hi]

theorem spare {aux : Finset (Tag (Fin l))} {K : Finset (Fin l)}
    (frame : Frame aux q K) {U : Finset (Tag (Fin l))}
    (h : Disjoint (keep frame ∪ U) (tags u)) : ∀ i, frame.a i ≠ u i := by
  intro i hi
  have hm : (i,u i) ∈ keep frame ∪ U :=
    mem_union_left _ (mem_union_left _ (mem_union_right _ ((member _ _ _).mpr hi.symm)))
  exact Finset.disjoint_left.mp h hm ((member _ _ _).mpr rfl)

end QAProbe.Record
#print axioms QAProbe.Record.fresh_mem
#print axioms QAProbe.Record.anchor_mem
#print axioms QAProbe.Record.misses_o
#print axioms QAProbe.Record.misses_z
#print axioms QAProbe.Record.depends
#print axioms QAProbe.Record.swap_base
#print axioms QAProbe.Record.swap_alt
#print axioms QAProbe.Record.spare
