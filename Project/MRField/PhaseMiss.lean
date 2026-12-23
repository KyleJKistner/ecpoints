import MRField.PhaseRecords

/-!
# Measuring failure of the joint test on all copies
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Phase
open Finset Function MRChecks MRChecks.Box
open MRField.Sampling.Uniform MRField.Sites
open scoped BigOperators Classical
variable {I : Type} [DecidableEq I] [Fintype I]
  {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {M : ℕ}

open Arrays MRChecks.Tags MRChecks.Relabel
variable {x u : Vertex I} {S : Finset (Tag I)}

open MeasureTheory
variable {p : ℕ} [Fact p.Prime]
    {Y : Type} [TopologicalSpace Y] {K : Finset I}
    {T V W : Finset (Tag I)} {E F Z U : Set (Space I Y)}
    {z : I} {R : Rules X Y} {D : Mesh x u M}

open Predicate

abbrev Doubles (J : Finset I) := ↥J.powerset

def moved (x u : Vertex I) (J : Finset I) (H : Doubles J) : Space I Y → Space I Y :=
  readAfter (turns x u H.val)

omit [Fintype I] in
theorem closed_moved (x u : Vertex I) (J : Finset I) (H : Doubles J) :
    Continuous (moved (Y := Y) x u J H) := continuous_read _

theorem group_test {L : Type} [Finite L] {P : L → Set (Space I Y)}
    (h : ∀ j, P j ∈ tests I Y S) :
    (⋂ j, P j) ∈ tests I Y S := by
  refine ⟨isClopen_iInter_of_finite (fun j => (h j).1),?_⟩
  intro v w e
  rw [Set.mem_iInter,Set.mem_iInter]
  exact forall_congr' fun j => (h j).2 _ _ e

theorem miss_test (x u : Vertex I) (J : Finset I) (hZ : Z ∈ tests I Y V)
    (hU : U ∈ tests I Y W) :
    Approximation.miss (moved x u J) U Z ∈ tests I Y
      (Finset.univ.biUnion (fun H : Doubles J => V.image (turns x u H.val)) ∪ W) := by
  have hc : (⋂ H : Doubles J, moved x u J H ⁻¹' Z) ∈ tests I Y
      (Finset.univ.biUnion (fun H : Doubles J => V.image (turns x u H.val))) := by
    apply group_test
    intro H
    exact larger (transport (directed x u H.val) hZ)
      (Finset.subset_biUnion_of_mem (fun j : Doubles J => V.image (turns x u j.val)) (mem_univ H))
  unfold Approximation.miss
  rw [Set.sdiff_eq]
  exact and_test hc ⟨hU.1.compl,fun _ _ e => not_congr (hU.2 _ _ e)⟩

namespace Mesh
variable (D : Mesh x u M)

omit [Fintype I] in
include D in
theorem covers (J : Finset I) (hv : inside M V) (hw : inside M W) :
    inside M (Finset.univ.biUnion (fun H : Doubles J => V.image (turns x u H.val)) ∪ W) := by
  refine inside.union ?_ hw
  intro t ht
  obtain ⟨H,_,h⟩ := mem_biUnion.mp ht
  obtain ⟨⟨i,n⟩,hn,rfl⟩ := mem_image.mp h
  change (if i ∈ H.val then Equiv.swap (x i) (u i) else Equiv.refl ℕ) n < M
  split
  · by_cases e : n = x i
    · rw [e,Equiv.swap_apply_left]; exact D.spare i
    by_cases b : n = u i
    · rw [b,Equiv.swap_apply_right]; exact D.below i
    rw [Equiv.swap_apply_of_ne_of_ne e b]
    exact hv _ hn
  exact hv _ hn

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem retained (B : Masks x K E) (R : Rules X Y) (z : I) (hZ : Z ∈ tests I Y V)
    (hi : inside M V) (h : Disjoint V (tags u))
    (w : Matrix X M) (hold : ∀ H ∈ (K.erase z).powerset, D.old B R z Z (D.duplicate w H)) :
    R.record (D.decode w) ∈ ⋂ H, moved x u (K.erase z) H ⁻¹' Z := by
  refine Set.mem_iInter.mpr fun H => ?_
  have he := (hZ.2 _ _ (R.locality (D.copied hi h w H.val))).mp (hold _ H.prop).2
  rw [R.natural (directed x u H.val)] at he
  exact he

end Mesh
end MRField.Phase
#print axioms MRField.Phase.Mesh.retained
