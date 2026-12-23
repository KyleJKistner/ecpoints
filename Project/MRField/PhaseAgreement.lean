import MRField.PhaseReplacement

/-!
# Identification of the full weight on a conditional fiber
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


namespace Mesh
variable (D : Mesh x u M) (B : Masks x K E)

def oldCorners (R : Rules X Y) (z : I) (Z : Set (Space I Y)) (w : Matrix X M)
    (H : Finset I) := D.old B R z Z (D.duplicate w H)

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem agreement (L : Reading R p T F) (hZ : Z ∈ tests I Y V)
    (hi : inside M B.support) (ht : inside M T) (hv : inside M V)
    (hs : Disjoint T (Predicate.tags u)) (off : (z,x z) ∉ V)
    (w : Matrix X M) (y : X z) {v : Finset I → ZMod p}
    (he : ∀ H ∈ (K.erase z).powerset, v H = values L x u z (D.decode w) y H) :
    D.label L (replace z (D.slot z) w y) = v ∅ ∧
    D.score (K.erase z) (D.old B R z Z) (D.label L) (replace z (D.slot z) w y) =
      uniformScore (K.erase z) (D.oldCorners B R z Z w) v := by
  constructor
  · have first := D.reads ht hs L w z y ∅
    rwa [D.empty,← he _ (by simp)] at first
  change uniformScore (K.erase z)
      (D.oldCorners B R z Z (replace z (D.slot z) w y))
      (fun H => D.label L (D.duplicate (replace z (D.slot z) w y) H)) = _
  refine score_congr ?_ (fun H hh _ => (D.reads ht hs L w z y H).trans (he H hh).symm)
  intro H hh
  have hz : z ∉ H := fun hz => notMem_erase z K (mem_powerset.mp hh hz)
  unfold oldCorners old
  rw [D.commute w z y hz]
  exact and_congr ((B.basic z).2 _ _
    (R.locality (D.skips (hi.down (B.sub z)) (B.off z) _ _)))
    (hZ.2 _ _ (R.locality (D.skips hv off _ _)))

end Mesh
end MRField.Phase
#print axioms MRField.Phase.Mesh.agreement
