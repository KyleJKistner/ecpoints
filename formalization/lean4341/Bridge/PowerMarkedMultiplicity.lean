import Bridge.PowerLocalConditioning

/-!
# Accounting for overlap in the original finite sample

A point may be in several cells. The error estimate can use a single
exceptional set on the original space, including when some cells
contain no point outside that set.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ECPoints.PowerLocal.Conditioning
open scoped Classical

variable {Ω ι : Type*} [Fintype ι] (R : ι → Ω → Prop)

/-- A deterministic cap on the number of recorded copies. -/
def MultiplicityLE (M : ℕ) : Prop :=
  ∀ x, (Finset.univ.filter (fun i => R i x)).card ≤ M

theorem unique_multiplicity (h : ∀ x i j, R i x → R j x → i = j) :
    MultiplicityLE R 1 := by
  intro x
  exact Finset.card_le_one.mpr fun i hi j hj =>
    h x i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

variable [Fintype Ω] {M : ℕ}

theorem MultiplicityLE.restrict (h : MultiplicityLE R M) (B : Ω → Prop) :
    ∑ i, prob (fun x => R i x ∧ B x) ≤ (M : ℝ) * prob B := by
  simp only [prob_eq_expect, Fintype.expect_eq_sum_div_card]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← mul_assoc, Finset.sum_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : B x
  · simp only [hx, and_true, ite_true, mul_one, Finset.sum_boole]
    exact_mod_cast h x
  · simp [hx]

theorem MultiplicityLE.total (h : MultiplicityLE R M) :
    ∑ i, prob (R i) ≤ M := by
  have hh := (h.restrict R (fun _ => True)).trans
    (mul_le_mul_of_nonneg_left (prob_le_one _) (Nat.cast_nonneg _))
  simpa only [and_true, mul_one] using hh

theorem MultiplicityLE.sum_loss (h : MultiplicityLE R M) {ε : ℝ} (he : 0 ≤ ε)
    (B : Ω → Prop) (loss : ι → ℝ)
    (bound : ∀ i, loss i ≤ ε * prob (R i) + prob (fun x => R i x ∧ B x)) :
    ∑ i, loss i ≤ (M : ℝ) * (ε + prob B) := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_comm _ ε]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.total R) he) (h.restrict R B)

end ECPoints.PowerLocal.Conditioning

#print axioms ECPoints.PowerLocal.Conditioning.unique_multiplicity
#print axioms ECPoints.PowerLocal.Conditioning.MultiplicityLE.sum_loss
