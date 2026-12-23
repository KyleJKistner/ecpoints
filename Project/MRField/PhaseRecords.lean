import MRField.MeshLocal
import MRField.PhaseComparison
import MRField.Masks

/-!
# A finite trial for an event on the observed records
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

structure Reading (R : Rules X Y) (p : ℕ) (T : Finset (Tag I)) (F : Set (Space I Y)) where
  value : Options X → ZMod p
  depends : ∀ v w, Coincide T v w → value v = value w
  zero : ∀ v, value v = 0 ↔ R.record v ∈ F

omit [Fintype I] [DecidableEq I] in
theorem inside.down (hs : inside M S) (h : T ⊆ S) : inside M T :=
  fun a ha => hs a (h ha)

omit [Fintype I] in
theorem inside.union (hs : inside M S) (ht : inside M T) : inside M (S ∪ T) :=
  fun a ha => (mem_union.mp ha).elim (hs a) (ht a)

namespace Mesh
variable (D : Mesh x u M) (B : Masks x K E) (R : Rules X Y)

def old (z : I) (Z : Set (Space I Y)) (w : Matrix X M) :=
  R.record (D.decode w) ∈ B.event z ∧ R.record (D.decode w) ∈ Z

def mask (i : I) (w : Matrix X M) := R.record (D.decode w) ∈ B.event i

def label (D : Mesh x u M) {R : Rules X Y} (L : Reading R p T F) (w : Matrix X M) :=
  L.value (D.decode w)

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [Fact p.Prime] in
theorem prepare (z : I) (L : Reading R p T F) (hZ : Z ∈ tests I Y V)
    (hi : inside M B.support) (ht : inside M T) (hv : inside M V)
    (ho : Disjoint B.support (Predicate.tags u)) (hs : Disjoint T (Predicate.tags u))
    (hh : Disjoint V (Predicate.tags u)) :
    D.Data (K.erase z) (D.old B R z Z) (D.label L) (D.mask B R) := by
  constructor
  · intro i _ w y
    exact and_congr ((B.basic z).2 _ _ ((R.locality (D.spare_same hi ho w i y)).down (B.sub z)))
      (hZ.2 _ _ (R.locality (D.spare_same hv hh w i y)))
  · intro i _ w y
    exact L.depends _ _ (D.spare_same ht hs w i y)
  · intro i _ j _ w y
    exact (B.basic i).2 _ _ ((R.locality (D.spare_same hi ho w j y)).down (B.sub i))
  · intro i _ w y
    exact (B.basic i).2 _ _ (R.locality (D.skips (hi.down (B.sub i)) (B.off i) w y))

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem events (hz : z ∈ K) (Z : Set (Space I Y)) (w : Matrix X M) :
    Data.passed (D.old B R z Z) (D.mask B R) (K.erase z) w ↔ R.record (D.decode w) ∈ E ∩ Z := by
  rw [Set.mem_inter_iff,B.partials z hz]
  unfold Data.passed old mask
  tauto

variable [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSpace Y] [OpensMeasurableSpace (Space I Y)]

theorem correlation (hz : z ∈ K) (L : Reading R p T F) (hZ : Z ∈ tests I Y V)
    (hF : F ∈ tests I Y T) (hi : inside M B.support) (ht : inside M T) (hv : inside M V) :
    Approximation.corr (R.law : Measure (Space I Y)) E F Z (1/(p:ℝ)) =
      prob (fun w => Data.passed (D.old B R z Z) (D.mask B R) (K.erase z) w ∧ D.label L w = 0) -
        prob (Data.passed (D.old B R z Z) (D.mask B R) (K.erase z)) * (1/(p:ℝ)) := by
  rw [Approximation.corr,D.law R (and_test (and_test B.cylinder hZ) hF) ((hi.union hv).union ht),
    D.law R (and_test B.cylinder hZ) (hi.union hv)]
  have e := funext fun w => propext (D.events B R hz Z w)
  simp only [e,label,L.zero,Set.mem_inter_iff]

end Mesh
end MRField.Phase
#print axioms MRField.Phase.Mesh.correlation
