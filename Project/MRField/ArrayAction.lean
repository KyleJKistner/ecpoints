import MRField.ArraySpace

/-!
# Relabeling every coordinate of an observation
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Arrays
open Set Filter MeasureTheory Topology
open MRChecks MRChecks.Relabel MRChecks.Tags
open scoped Classical MeasureTheory
variable {k : ℕ} {ι Γ L Y : Type}


def readAfter (σ : Perm ι) (x : Space ι Y) : Space ι Y :=
  fun w => x (relabel σ w)

theorem restore {σ : Perm ι} (h : Directions σ) (x : Space ι Y) :
    readAfter σ (readAfter σ.symm x) = x := by
  funext w
  simp only [readAfter,cancel h]

theorem continuous_read [TopologicalSpace Y] (σ : Perm ι) :
    Continuous (readAfter (Y := Y) σ) :=
  continuous_pi fun w => continuous_apply (relabel σ w)

variable [MeasurableSpace Y]

def action (σ : Perm ι) : Space ι Y ≃ᵐ Space ι Y :=
  if h : Directions σ then
    { toFun := readAfter σ
      invFun := readAfter σ.symm
      left_inv := restore (Tags.inverse h)
      right_inv := restore h
      measurable_toFun := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
      measurable_invFun := measurable_pi_iff.mpr fun _ => measurable_pi_apply _ }
  else MeasurableEquiv.refl _

variable {σ : Perm ι}

theorem action_eq (h : Directions σ) : (action σ : Space ι Y → Space ι Y) = readAfter σ := by
  rw [action,dite_eq_left h]
  rfl

theorem symm_eq (h : Directions σ) :
    ((action σ).symm : Space ι Y → Space ι Y) = readAfter σ.symm := by
  rw [action,dite_eq_left h]
  rfl

variable [Fintype ι] [DecidableEq ι] [TopologicalSpace Y]

omit [MeasurableSpace Y] in
theorem transport (h : Directions σ) {I : Finset (Tag ι)} {E : Set (Space ι Y)}
    (he : E ∈ tests ι Y I) :
    readAfter σ ⁻¹' E ∈ tests ι Y (I.image σ) := by
  refine ⟨he.1.preimage (continuous_read σ),?_⟩
  intro x y ha
  apply he.2 (readAfter σ x) (readAfter σ y)
  intro w hw
  apply ha (relabel σ w)
  rw [used_move h]
  exact Finset.image_mono σ hw

end MRField.Arrays
#print axioms MRField.Arrays.transport
