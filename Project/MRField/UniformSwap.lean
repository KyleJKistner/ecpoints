import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.GCongr
import Mathlib.Basic.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Resampling one coordinate of a uniform finite product
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  {Ω : Type} [Fintype Ω] {V : Type}


def swapOut (i : I) : (∀ j, X j) × X i ≃ (∀ j, X j) × X i where
  toFun z := (update z.1 i z.2,z.1 i)
  invFun z := (update z.1 i z.2,z.1 i)
  left_inv _ := by simp
  right_inv _ := by simp

theorem resample (i : I) [Nonempty (X i)] (f : (∀ j, X j) → ℝ) :
    (𝔼 z, f z) = 𝔼 z, 𝔼 y, f (update z i y) := by
  have he := Fintype.expect_equiv (swapOut (X := X) i)
    (fun z => f (update z.1 i z.2)) (fun z => f z.1) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product] at he
  simpa only [Fintype.expect_const] using he.symm

theorem marginal [∀ i, Nonempty (X i)] (i : I) (f : X i → ℝ) :
    (𝔼 z : ∀ j, X j, f (z i)) = 𝔼 y, f y := by
  rw [resample i]
  simp only [update_self,Fintype.expect_const]

def prob (P : Ω → Prop) : ℝ := 𝔼 w, if P w then 1 else 0

theorem uniform (P : Ω → Prop) :
    prob P = (Nat.card {w // P w} : ℝ) / Fintype.card Ω := by
  rw [prob,Fintype.expect_eq_sum_div_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [sum_boole]

omit [DecidableEq I] in
theorem union (F : I → Ω → Prop) (P : Ω → Prop) (h : ∀ w, P w → ∃ j, F j w) :
    prob P ≤ ∑ j, prob (F j) := by
  unfold prob
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro w _
  have hn (j : I) (_ : j ∈ (univ : Finset I)) :
      0 ≤ (if F j w then (1:ℝ) else 0) := by split <;> simp
  split
  next hw =>
    obtain ⟨j,hj⟩ := h w hw
    exact le_trans (by rw [ite_eq_left hj]) (single_le_sum hn (mem_univ j))
  exact sum_nonneg hn

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.resample
