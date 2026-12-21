import Bridge.ProcyclicTiltEndpointDifference

/-!
# Uniform sampling of a potentially rare feasible vector
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval
open Filter Finset
open scoped Topology Classical


open ECPoints.Conductor
variable {c D P C M γ ε : ℝ} {k : ℕ}
local notation "η₀" => (1/20 : ℝ)

/-- The denominator may shrink with the entire retained label vector. -/
theorem ratio (hD : 0 < D) (hp : 1 ≤ P) (hc : 0 < c)
    (ε : ℝ) (hε : 0 < ε) (C M : ℝ) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ a b u B : ℝ, 0 ≤ u → u ≤ 1 →
      |a - u * B| ≤ M * losError c η₀ X → |b-B| ≤ M * losError c η₀ X →
      1 ≤ D * vectorBudget P C k X * B →
      0 < b ∧ |a / b - u| < ε := by
  have hη : 0 < η₀ := by norm_num
  filter_upwards [conditional_sampling_uniform (C := C) (K := M) hD hp hc hη k hε,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
      with X cond hx
  intro a b u B hu hu' ha hb low
  have hP : 0 < P := zero_lt_one.trans_le hp
  have pos : 0 < B := pos_of_mul_pos_right (zero_lt_one.trans_le low)
    (by unfold vectorBudget; positivity)
  have norm : ‖((u * B : ℝ) : ℂ)‖ ≤ B := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hu pos.le)]
    exact mul_le_of_le_one_left pos.le hu'
  have err : ‖(a : ℂ) - ((u * B : ℝ) : ℂ)‖ ≤ M * losError c η₀ X := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact ha
  obtain ⟨bp,h⟩ := cond a _ b B norm err hb low
  rw [← Complex.ofReal_div,← Complex.ofReal_div,mul_div_cancel_right₀ u pos.ne',
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  exact ⟨bp,lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _)
    (one_le_pow₀ (show 1 ≤ Real.log (Real.log X) from hx))) h⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.ratio
