import MRField.PhaseMesh
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Describing the doubled product using all subsets of the directions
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

namespace Mesh
variable (D : Mesh x u M)

def pos (i : I) := (i,D.slot i)

def duplicate (w : Matrix X M) (H : Finset I) : Matrix X M :=
  fun t => if t.1.1 ∈ H ∧ t.1.2 = D.slot t.1.1 then w (t.1,true) else w t

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
@[simp] theorem empty (w : Matrix X M) : D.duplicate w ∅ = w := by
  funext t
  simp [duplicate]

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem insert (w : Matrix X M) (H : Finset I) (i : I) :
    copyAt (D.pos i) (D.duplicate w H) = D.duplicate w (insert i H) := by
  funext t
  obtain ⟨⟨j,t⟩,b⟩ := t
  have tr (k : I × Fin M) : D.duplicate w H (k,true) = w (k,true) := by
    simp [duplicate]
  unfold copyAt
  rw [tr]
  cases b
  · by_cases e : j = i
    · subst j
      by_cases h : t = D.slot i
      · subst t; simp [duplicate,pos]
      simp [update_of_ne,duplicate,pos,h]
    simp [update_of_ne,duplicate,pos,e]
  simp [update_of_ne,duplicate]

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem corners (f : Matrix X M → ℝ) (l : List I) (hl : l.Nodup) (w : Matrix X M) :
    cube f (l.map D.pos) w = ∏ H ∈ l.toFinset.powerset, f (D.duplicate w H) := by
  induction l generalizing f with
  | nil => simp [cube]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,cube,ih _ hl,List.toFinset_cons,
      prod_powerset_insert (by simpa using hi : i ∉ l.toFinset)]
    simp only [both,Mesh.insert,prod_mul_distrib]

end Mesh
end MRField.Phase
#print axioms MRField.Phase.Mesh.corners
