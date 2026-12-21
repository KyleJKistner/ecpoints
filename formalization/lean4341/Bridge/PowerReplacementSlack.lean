import Bridge.PowerReplacementBudget

/-!
# Width-two budget from counts

Here t bounds the total number of effective places and m is the number
of distinct effective places still to be exposed. The proof covers
both a direct pair of integer counts and the predicted frequency windows.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.PowerLocal.Replacement

def allowance (c t m : ℕ) := c + 2 * (t-m)

variable {c t m : ℕ}

/-- A sufficient integer inequality for the exact rational block budget. -/
theorem slack (h : 12 * allowance c t m ≤ 19 * m) :
    (2 : ℚ)^allowance c t m ≤ 3^m := by
  apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,← pow_mul,mul_comm _ 12,mul_comm m]
  apply (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h).trans
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- A mass u with error δ. The lower mass may be used even when the
bound t has been rounded down to an integer. -/
structure Window (u δ : ℚ) (c t m : ℕ) : Prop where
  fixed : (c:ℚ) ≤ δ
  total : (t:ℚ) ≤ u + δ
  selected : 19*u/20 - δ ≤ (m:ℚ)

namespace Window
variable {u δ : ℚ} (w : Window u δ c t m)
include w

theorem bound : (allowance c t m : ℚ) ≤ u/10 + 5*δ := by
  by_cases le : m ≤ t
  · rw [allowance,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub le]
    linarith only [w.fixed,w.total,w.selected]
  · rw [allowance,Nat.sub_eq_zero_of_le (le_of_not_ge le),mul_zero,add_zero]
    linarith only [w.fixed,w.total,Nat.cast_nonneg (α := ℚ) c,Nat.cast_nonneg (α := ℚ) t]

theorem paper_cut (small : 44 * δ ≤ 3 * u) :
    2 * allowance c t m ≤ m := by
  have h : 2 * (allowance c t m:ℚ) ≤ m := by
    linarith only [w.bound,w.selected,small]
  exact_mod_cast h

theorem budget (small : 1580 * δ ≤ 337 * u) :
    (2:ℚ)^allowance c t m ≤ 3^m := by
  apply slack
  have h : 12 * (allowance c t m:ℚ) ≤ 19 * (m:ℚ) := by
    linarith only [w.bound,w.selected,small]
  exact_mod_cast h

end Window
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Window.paper_cut
#print axioms ECPoints.PowerLocal.Replacement.Window.budget
