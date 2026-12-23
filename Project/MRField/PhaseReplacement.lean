import MRField.PhaseFinish
import MRField.JointPhase

/-!
# Agreement of a one-option resampling on every doubled corner

All changes are made to the option itself before the marking rules
are evaluated. No resampling is done on a recorded label.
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

def choose (x : Vertex I) (z : I) (v : Options X) (y : X z) : Options X :=
  update v z (update (v z) (x z) y)

def values (L : Reading R p T F) (x u : Vertex I) (z : I)
    (v : Options X) (y : X z) (H : Finset I) : ZMod p :=
  L.value (permute X (turns x u H) (choose x z v y))

namespace Mesh
variable (D : Mesh x u M)
omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem same (ht : inside M T) (w : Matrix X M) (z : I) (y : X z) :
    Coincide T (D.decode (replace z (D.slot z) w y)) (choose x z (D.decode w) y) := by
  intro i n ht'
  by_cases e : i = z
  · subst i
    unfold choose
    rw [update_self]
    by_cases h : n = x z
    · subst n
      rw [update_self,D.first _ _ _ (D.below _) (D.distinct _)]
      exact (by simp [replace,slot])
    rw [update_of_ne h]
    exact D.skips (ht.down (erase_subset (z,x z) T)) (notMem_erase _ _) w _
      z n (mem_erase.mpr ⟨by simp [h],ht'⟩)
  unfold choose
  rw [update_of_ne e]
  exact D.skips (ht.down (erase_subset (z,x z) T)) (notMem_erase _ _) w _
    i n (mem_erase.mpr ⟨by simp [e],ht'⟩)

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem commute (w : Matrix X M) (z : I) (y : X z) {H : Finset I} (hz : z ∉ H) :
    D.duplicate (replace z (D.slot z) w y) H =
      replace z (D.slot z) (D.duplicate w H) y := by
  funext t
  by_cases h : t = ((z,D.slot z),false)
  · subst t; simp [duplicate,replace,hz]
  simp only [duplicate,replace,update_of_ne h,
    update_of_ne (by simp : (t.1,true) ≠ ((z,D.slot z),false))]

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [TopologicalSpace Y] [Fact p.Prime] in
theorem reads (ht : inside M T) (hs : Disjoint T (Predicate.tags u))
    (L : Reading R p T F) (w : Matrix X M) (z : I) (y : X z) (H : Finset I) :
    D.label L (D.duplicate (replace z (D.slot z) w y) H) =
      values L x u z (D.decode w) y H := by
  apply L.depends
  intro i n hn
  rw [D.copied ht hs (replace z (D.slot z) w y) H i n hn]
  have hi : inside M (T.image (turns x u H)) := by
    have hm := D.covers H ht (show inside M (∅ : Finset (Tag I)) by simp [inside])
    exact hm.down ((subset_biUnion_of_mem (fun j : Doubles H => T.image (turns x u j.val))
      (mem_univ (⟨H,mem_powerset.mpr (Finset.Subset.refl _)⟩ : Doubles H))).trans subset_union_left)
  exact D.same hi w z y i ((turns x u H) (i,n)).2 (mem_image.mpr ⟨(i,n),hn,rfl⟩)

end Mesh
end MRField.Phase
#print axioms MRField.Phase.Mesh.reads
