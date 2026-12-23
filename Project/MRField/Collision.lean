import MRField.UniformSwap

/-!
# Collision probability for a finite grid of independent alternatives
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  {Ω : Type} [Fintype Ω] {V : Type}


variable [Nonempty Ω] {a : ℝ}

theorem one_pair (v : Ω → V) (h : ∀ y, prob (fun w => v w = y) ≤ a)
    (i j : I) (hne : j ≠ i) :
    prob (fun z : I → Ω => v (z i) = v (z j)) ≤ a := by
  unfold prob
  rw [resample i]
  apply expect_le univ_nonempty
  intro z _
  simp only [update_self,update_of_ne hne]
  exact h (v (z j))

theorem clash (I : Type) [Fintype I] [DecidableEq I]
    (v : Ω → V) (ha : 0 ≤ a) (h : ∀ y, prob (fun w => v w = y) ≤ a) :
    prob (fun z : I → Ω => ¬ Injective (v ∘ z)) ≤ (Fintype.card I : ℝ)^2 * a := by
  let bad (b : I × I) (z : I → Ω) := b.2 ≠ b.1 ∧ v (z b.1) = v (z b.2)
  refine le_trans (Uniform.union bad _ ?_) ?_
  · intro z hz
    by_contra hh
    apply hz
    intro i j he
    by_contra hn
    exact hh ⟨(i,j),Ne.symm hn,he⟩
  calc
    _ ≤ ∑ _ : I × I, a := by
      refine sum_le_sum fun ⟨i,j⟩ _ => ?_
      by_cases hne : j ≠ i
      · simpa [bad,hne] using one_pair v h i j hne
      · simpa [bad,not_not.mp hne,prob] using ha
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul,sq]

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.clash
