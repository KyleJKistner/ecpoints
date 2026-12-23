import MRField.PhaseTest

/-!
# Passing the full frequency test from signed expectations

The finite model retains the actual distribution of the residual score
and gives the chosen coordinate a fresh uniform label.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Phase
open MRChecks MRChecks.Masked MRChecks.Sampling Finset
open scoped BigOperators Classical
variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] {δ r : ℝ}

variable (T : Trial p) (keep : Input T → Prop)
    (hb : ∀ x, |T.residual x| ≤ 1)

def sign (z : ℝ) : ℝ := if 0 ≤ z then 1 else -1

theorem multiply (z : ℝ) : z * sign z = |z| := by
  unfold sign
  split
  next h => rw [abs_of_nonneg h,mul_one]
  next h => rw [abs_of_neg (not_le.mp h),mul_neg_one]

theorem total (hu : UniformLabel keep T.label T.residual δ) :
    (∑ s, |discrepancy T keep hb s|) ≤ δ := by
  let f (a : ZMod p) (b : ℝ) := if h : b ∈ Set.range T.residual then
    sign (discrepancy T keep hb (a,⟨b,h⟩)) else 0
  have hf (a b) : |f a b| ≤ 1 := by
    unfold f sign
    split_ifs <;> simp
  have hx (a) (w : Input T) : f a (T.residual w) =
      sign (discrepancy T keep hb (a,val T w)) := by
    have h : T.residual w ∈ Set.range T.residual := ⟨w,rfl⟩
    simp only [f,dite_eq_left h,val]
  have he := (abs_le.mp (hu f hf)).2
  simp only [hx] at he
  simp_rw [← multiply]
  exact (gap T keep hb (fun s => sign (discrepancy T keep hb s))).trans_le he

include hb in
theorem finiteTest (hu : UniformLabel keep T.label T.residual δ)
    (hl : (𝔼 w, |if keep w then 0 else T.residual w|) ≤ r + δ) :
    Approximation.FiniteTest p T.dirs.length (correlation T) r δ := by
  let L := modelLaw T keep hb
  refine ⟨T,L,inferInstance,report T keep hb,rfl,rfl,?_,?_,?_,total T keep hb hu⟩
  · intro w s h
    unfold report at h
    split at h
    · cases Option.some.inj h; rfl
    contradiction
  · intro w s h
    unfold report at h
    split at h
    · cases Option.some.inj h; rfl
    contradiction
  · refine le_trans (le_of_eq (expect_congr rfl ?_)) hl
    intro w _
    by_cases h : keep w <;> simp [Sampling.discard,report,h]

end MRField.Phase
#print axioms MRField.Phase.finiteTest
