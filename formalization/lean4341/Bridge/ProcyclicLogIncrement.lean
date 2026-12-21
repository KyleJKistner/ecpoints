import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The logarithmic-integral increment on a prime interval

For endpoints above one the basepoint cancels. The main term is at
least the length of the interval divided by the log of any upper bound.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ECPoints.Conductor
open MeasureTheory Set

def primeMain (t : ℝ) : ℝ := ∫ x in (2 : ℝ)..t, (Real.log x)⁻¹

theorem prime_integrable {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun x => (Real.log x)⁻¹) volume a b := by
  have h : ∀ x ∈ uIcc a b, 1 < x :=
    fun _ hx => (lt_min ha hb).trans_le hx.1
  apply ContinuousOn.intervalIntegrable
  exact (Real.continuousOn_log.mono
    (fun x hx => (zero_lt_one.trans (h x hx)).ne')).inv₀
    (fun x hx => (Real.log_pos (h x hx)).ne')

theorem prime_increment {a b X : ℝ} (ha : 1 < a) (hab : a ≤ b) (hb : b ≤ X) :
    (b-a) / Real.log X ≤ primeMain b - primeMain a := by
  have hi := prime_integrable ha (ha.trans_le hab)
  have add := intervalIntegral.integral_add_adjacent_intervals
    (prime_integrable (by norm_num : (1:ℝ) < 2) ha) hi
  have base : primeMain b - primeMain a = ∫ x in a..b, (Real.log x)⁻¹ :=
    sub_eq_iff_eq_add'.mpr add.symm
  rw [base,div_eq_mul_inv,← smul_eq_mul,← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hi ?_
  intro x hx
  exact inv_anti₀ (Real.log_pos (ha.trans_le hx.1))
    (Real.log_le_log (zero_lt_one.trans (ha.trans_le hx.1)) (hx.2.trans hb))

end ECPoints.Conductor

#print axioms ECPoints.Conductor.prime_increment
