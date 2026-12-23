import MRField.PhaseMiss

/-!
# A conditional label bound implies the finite test from the manuscript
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

open Predicate Approximation
variable [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSpace Y] [OpensMeasurableSpace (Space I Y)]

namespace Mesh
variable (D : Mesh x u M) (B : Masks x K E) (R : Rules X Y)

def live (U : Set (Space I Y)) (bad : Matrix X M → Prop) (w : Matrix X M) :=
  R.record (D.decode w) ∈ U ∧ ¬ bad w

theorem finish (hz : z ∈ K) (L : Reading R p T F) (hZ : Z ∈ tests I Y V)
    (hF : F ∈ tests I Y T) (hU : U ∈ tests I Y W)
    (hi : inside M B.support) (ht : inside M T) (hv : inside M V) (hw : inside M W)
    (ho : Disjoint B.support (tags u)) (hs : Disjoint T (tags u)) (hh : Disjoint V (tags u))
    (off : (z,x z) ∉ W)
    {δ : ℝ} (hd : 0 < δ) (bad : Matrix X M → Prop) (hb : prob bad ≤ δ)
    (hold : ∀ w y, bad (replace z (D.slot z) w y) ↔ bad w)
    (hf : ∀ w, D.live R U bad w →
      UniformLabel (fun _ => True) (D.label L ∘ replace z (D.slot z) w)
        (D.score (K.erase z) (D.old B R z Z) (D.label L) ∘ replace z (D.slot z) w) δ) :
    FiniteTest p (K.erase z).card (corr (R.law : Measure (Space I Y)) E F Z (1/(p:ℝ)))
      ((R.law : Measure (Space I Y)).real (miss (moved x u (K.erase z)) U Z)) δ := by
  rw [D.correlation B R hz L hZ hF hi ht hv]
  have s := D.prepare B R z L hZ hi ht hv ho hs hh
  have hlo (w : Matrix X M) (y : X z) :
      D.live R U bad (replace z (D.slot z) w y) ↔ D.live R U bad w :=
    and_congr (hU.2 _ _ (R.locality (D.skips hw off w _))) (not_congr (hold w y))
  have hh' := D.law R (miss_test x u (K.erase z) hZ hU) (D.covers _ hv hw)
  refine s.compare z hlo hd.le hf ?_ hh'.ge hb
  intro w hall no
  by_cases h : bad w
  · exact Or.inr h
  exact Or.inl ⟨D.retained B R z hZ hv hh w hall,fun hu => no ⟨hu,h⟩⟩

end Mesh
end MRField.Phase
#print axioms MRField.Phase.Mesh.finish
