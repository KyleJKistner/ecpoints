import MRField.ArraySpace

/-!
# Grouping a cylinder by the displayed index each factor omits
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace MRField.Phase
open Arrays MRChecks MRChecks.Tags MRChecks.Relabel
open scoped Classical
variable {I Y : Type} [DecidableEq I] [Fintype I] [TopologicalSpace Y]
    {x u : Vertex I} {K J : Finset I} {S T : Finset (Tag I)} {E A : Set (Space I Y)}

theorem larger (he : E ∈ tests I Y S) (h : S ⊆ T) : E ∈ tests I Y T :=
  ⟨he.1,fun _ _ e => he.2 _ _ (e.down h)⟩

theorem and_test (he : E ∈ tests I Y S) (ha : A ∈ tests I Y T) :
    E ∩ A ∈ tests I Y (S ∪ T) :=
  ⟨he.1.inter ha.1,fun _ _ e =>
    and_congr (he.2 _ _ (e.down Finset.subset_union_left))
      (ha.2 _ _ (e.down Finset.subset_union_right))⟩

theorem all_test (S : Finset (Tag I)) : Set.univ ∈ tests I Y S :=
  ⟨isClopen_univ,fun _ _ _ => Iff.rfl⟩

structure Masks (x : Vertex I) (K : Finset I) (E : Set (Space I Y)) where
  tags : I → Finset (Tag I)
  event : I → Set (Space I Y)
  off : ∀ i, (i,x i) ∉ tags i
  basic : ∀ i, event i ∈ tests I Y (tags i)
  agrees : ∀ w, w ∈ E ↔ ∀ i ∈ K, w ∈ event i

theorem group (h : E ∈ groupPieces (tests I Y) x K) : Nonempty (Masks x K E) := by
  change Piece (tests I Y) x (↑K) E at h
  induction h with
  | all =>
    exact ⟨⟨fun _ => ∅,fun _ => Set.univ,by simp,fun _ => all_test _,by simp⟩⟩
  | atom i hi S off W hw =>
    refine ⟨⟨fun j => if j = i then S else ∅,fun j => if j = i then W else Set.univ,
      ?_,?_,?_⟩⟩
    · intro j; by_cases h : j = i
      · subst j; simpa using off
      simp [h]
    · intro j; by_cases h : j = i
      · simpa only [h,ite_true] using hw
      simp only [ite_eq_right h]; exact all_test _
    · intro w
      constructor
      · intro hw' j _
        split <;> simp [hw']
      intro e
      simpa using e i hi
  | inter B W _ _ i j =>
    obtain ⟨a⟩ := i
    obtain ⟨b⟩ := j
    refine ⟨⟨fun i => a.tags i ∪ b.tags i,fun i => a.event i ∩ b.event i,
      fun i => by simp [a.off,b.off],fun i => and_test (a.basic i) (b.basic i),?_⟩⟩
    intro w
    rw [Set.mem_inter_iff,a.agrees,b.agrees]
    exact ⟨fun e i hi => ⟨e.1 i hi,e.2 i hi⟩,
      fun e => ⟨fun i h => (e i h).1,fun i h => (e i h).2⟩⟩

namespace Masks
variable (B : Masks x K E)

def support := Finset.univ.biUnion B.tags

theorem sub (i : I) : B.tags i ⊆ B.support :=
  Finset.subset_biUnion_of_mem B.tags (Finset.mem_univ i)

theorem cylinder (B : Masks x K E) : E ∈ tests I Y B.support := by
  have e : E = ⋂ i : K, B.event i.val := by
    ext w
    rw [B.agrees,Set.mem_iInter]
    exact ⟨fun h i => h i.val i.prop,fun h i hi => h ⟨i,hi⟩⟩
  refine ⟨e.symm ▸ isClopen_iInter_of_finite (fun i : K => (B.basic i).1),?_⟩
  intro v w h
  simp only [B.agrees]
  exact forall_congr' fun i => forall_congr' fun _ => (B.basic i).2 _ _ (h.down (B.sub i))

theorem partials (z : I) (hz : z ∈ K) (w : Space I Y) :
    w ∈ E ↔ w ∈ B.event z ∧ ∀ i ∈ K.erase z, w ∈ B.event i := by
  rw [B.agrees]
  refine ⟨fun f => ⟨f z hz,fun i hi => f i (Finset.mem_erase.mp hi).2⟩,?_⟩
  intro a i hi
  by_cases h : i = z
  · exact h.symm ▸ a.1
  exact a.2 i (Finset.mem_erase.mpr ⟨h,hi⟩)

end Masks
end MRField.Phase
#print axioms MRField.Phase.group
