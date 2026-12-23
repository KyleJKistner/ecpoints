import MRField.ChoicesTotal

/-! # Numerical requirements for the genuine local exposure -/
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
variable (P : Bounds)

structure Large (P : Bounds) : Prop where
  one : (budgetSize N : ℝ) + 1 ≤ P.D
  start : ∀ H : Block N, (baseSize N H : ℝ) ≤ P.D
  deep : Nat.card N.parameter.ker < P.depth
  width : Nat.card (Block N) ≤ P.branches

structure Supply (P : Bounds) : Prop where
  more : 0 < Fintype.card I
  sparse : (budgetSize N : ℝ) * R.fixed.card ≤ P.R * Fintype.card I
  plenty : 4 * P.R * Fintype.card I ≤ ∑ i, credit (R.split i)

theorem ready [Fintype (Block N)] (hl : Large (N := N) P)
    (hs : R.Supply P) (hw : within N (R.θ R.base) (R.sites univ R.base)) :
    R.board.Ready (budgetSize N) P := by
  have hstep : (stepSize A p a : ℝ) ≤ budgetSize N :=
    Nat.cast_le.mpr (Nat.le_add_right _ _)
  refine ⟨⟨hs.more,hl.one,fun H => (R.outside_bound H).trans hs.sparse,
    R.balanced hw,hs.plenty⟩,R.size_cost,?_,?_,hl.deep,?_⟩
  · intro H x
    change (baseSize N H : ℝ) + (stepSize A p a : ℝ) * (R.sites ∅ x).card ≤ _
    rw [R.fixed_size,add_comm]
    exact add_le_add ((mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)).trans hs.sparse)
      (hl.start H)
  · linarith [hl.one]
  · rw [← Nat.card_eq_fintype_card]
    exact hl.width

end Choices
end MRField.Ambient
#print axioms MRField.Ambient.Choices.ready
