import MRField.RankProcess

/-! # Realize the balanced order by ordering the actual positions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Sampling.Uniform
open Finset Function MRChecks MRChecks.Quotas MRChecks.Histories MRChecks.Balance
open scoped Classical BigOperators
variable {I H J : Type} [Fintype I] [Fintype J] [DecidableEq J] (c : I → J)
  (P : Bounds) (score : H → J → ℝ) (split : J → ℝ) (outside : H → ℝ)

def amounts (j : J) := Fintype.card {i : I // c i = j}

omit [Fintype J] in
theorem amount_sum (j : J) : amounts c j = ∑ i, if c i = j then 1 else 0 := by
  rw [amounts,Fintype.card_subtype]
  simp

theorem amount_size : size (amounts c) = Fintype.card I := by
  simp_rw [size,amount_sum]
  rw [sum_comm]
  simp

theorem weighted (f : J → ℝ) : ∑ j, (amounts c j : ℝ) * f j = ∑ i, f (c i) := by
  simp_rw [amount_sum,Nat.cast_sum,Finset.sum_mul]
  rw [sum_comm]
  simp

omit [Fintype J] in
theorem slots {n : ℕ} {f : ℕ → J} (he : count f n = amounts c) :
    ∃ t : Fin n ≃ I, ∀ u, c (t u) = f u.val := by
  let g : Fin n → J := fun u => f u.val
  have hh (j : J) : Fintype.card {i // g i = j} = Fintype.card {i // c i = j} := by
    have e := congrFun he j
    rw [count,← Fin.sum_univ_eq_sum_range] at e
    exact (amount_sum g j).trans e
  let t := fun j => Fintype.equivOfCardEq (hh j)
  exact ⟨Equiv.ofFiberEquiv t,Equiv.ofFiberEquiv_map t⟩

variable [Nonempty J]
theorem order_slots (h : Totals P (amounts c) score split outside) :
    ∃ f : ℕ → J, ∃ t : Fin (size (amounts c)) ≃ I,
      Good P (amounts c) score split outside f ∧ ∀ u, c (t u) = f u.val := by
  obtain ⟨f,hf,ho⟩ := Quotas.order _ _ _ _ _ h
  obtain ⟨t,ht⟩ := slots c hf
  exact ⟨f,t,ho,ht⟩

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.order_slots
