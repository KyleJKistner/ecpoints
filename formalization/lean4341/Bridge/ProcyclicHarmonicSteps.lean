import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A real-variable summation lemma for logarithmic windows

If a nonnegative increasing F has y times its increment over one
unit tending to d, then F divided by log y tends to d. No error
term on the window estimate is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Real Filter Finset
open scoped Topology Classical


theorem log_increment {y : ℝ} (hy : 0 < y) :
    y/(y+1) ≤ y * (log (y+1) - log y) ∧ y * (log (y+1) - log y) ≤ 1 := by
  have h := add_pos hy zero_lt_one
  have hl := Real.log_le_sub_one_of_pos (div_pos hy h)
  have hr := Real.log_le_sub_one_of_pos (div_pos h hy)
  rw [log_div hy.ne' h.ne'] at hl
  rw [log_div h.ne' hy.ne'] at hr
  constructor
  · have he : y - y * (y/(y+1)) = y/(y+1) := by field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left hl hy.le,he]
  · have he : y * ((y+1)/y) = y+1 := by field_simp
    linarith only [mul_le_mul_of_nonneg_left hr hy.le,he]

theorem next_ratio :
    Tendsto (fun y : ℝ => y/(y+1)) atTop (𝓝 1) := by
  have inc : Tendsto (fun y : ℝ => y+1) atTop atTop :=
    tendsto_atTop_mono (fun y => le_add_of_nonneg_right zero_le_one) tendsto_id
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub (inc.const_div_atTop 1)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  have hv : 0 < y+1 := add_pos hy zero_lt_one
  field_simp
  ring


theorem scaled_log :
    Tendsto (fun y : ℝ => y * (log (y+1)-log y)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' next_ratio tendsto_const_nhds
    ((eventually_gt_atTop (0:ℝ)).mono fun _ h => (log_increment h).1)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ h => (log_increment h).2)

variable {F : ℝ → ℝ} {d e : ℝ}

theorem step_ratio
    (h : Tendsto (fun y => y * (F (y+1) - F y)) atTop (𝓝 d)) :
    Tendsto (fun y => (F (y+1)-F y)/(log (y+1)-log y)) atTop (𝓝 d) := by
  have r := h.div scaled_log one_ne_zero
  rw [div_one] at r
  refine r.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  exact mul_div_mul_left _ _ hy.ne'

theorem step_error (h : Tendsto (fun y => y * (F (y+1) - F y)) atTop (𝓝 d))
    (he : 0 < e) :
    ∀ᶠ y in atTop,
      |F (y+1)-F y - d * (log (y+1)-log y)| ≤ e * (log (y+1)-log y) := by
  filter_upwards [Metric.tendsto_nhds.mp (step_ratio h) e he,
    eventually_gt_atTop (0:ℝ)] with y hh hy
  rw [Real.dist_eq] at hh
  have inc : 0 < log (y+1)-log y := sub_pos.mpr
    (Real.log_lt_log hy (lt_add_one y))
  rw [div_sub' inc.ne',mul_comm _ d,abs_div,abs_of_pos inc] at hh
  exact (div_le_iff₀ inc).mp hh.le

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.log_increment
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.next_ratio
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.scaled_log
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.step_ratio
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.step_error
