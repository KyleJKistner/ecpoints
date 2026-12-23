import MRField.IndependentChoices

/-! # Old and new sites contribute exactly the cost of their respective indices -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)
open Sampling Sampling.Uniform MRChecks.Quotas Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)]

namespace Choices
variable {N} (R : Choices N X)

theorem mark_inj (x : ∀ i, X i) : Injective (R.mark x) :=
  fun _ _ h => R.distinct x (congrArg (site k) h)

theorem total (H : Block N) (u : Finset I) (x : ∀ i, X i) :
    (∑ v ∈ R.sites u x, (gain N H (R.θ x) v : ℝ)) =
      R.outside H + ∑ i ∈ u, (R.charges H i : ℝ) := by
  have h : Disjoint R.fixed (u.filter R.live) :=
    disjoint_left.mpr (fun i hi hu => R.disjoint i hi (mem_filter.mp hu).2)
  unfold sites
  rw [sum_image (R.mark_inj x).injOn,indices,sum_union h]
  have he (i : I) : gain N H (R.θ x) (R.mark x i) = R.cost H i := R.gains H i x
  simp only [he,outside,charges,sum_filter,apply_ite (Int.cast : ℤ → ℝ),Int.cast_zero]

theorem fixed_size (x : ∀ i, X i) :
    (R.sites ∅ x).card = R.fixed.card := by
  rw [sites,card_image_of_injective _ (R.mark_inj x)]
  simp only [indices,filter_empty,union_empty]

theorem size_cost (H : Block N) (i : I) : |R.charges H i| ≤ budgetSize N := by
  unfold charges
  split
  · exact gain_bound N H _ _
  simp

theorem outside_bound (H : Block N) : |R.outside H| ≤ (budgetSize N : ℝ) * R.fixed.card := by
  have ht := total_bound N H (R.θ R.base) (R.sites ∅ R.base)
  simpa only [R.total,Finset.sum_empty,add_zero,R.fixed_size] using ht

theorem balanced (h : within N (R.θ R.base) (R.sites univ R.base)) (H : Block N) :
    R.outside H + ∑ i, (R.charges H i : ℝ) ≤ 0 := by
  rw [← R.total H univ R.base]
  exact_mod_cast h H

end Choices
end MRField.Ambient
#print axioms MRField.Ambient.Choices.total
#print axioms MRField.Ambient.Choices.outside_bound
