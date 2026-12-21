import Bridge.ConductorConditional

/-! Interval estimates for abelian.tex, lines 303–313. -/
namespace ECPoints.Conductor
open Filter Topology

/-- Residue degrees, support deletions and the LOS exponential fit a common envelope.
Here c may be decreased to at most 1/2. -/
theorem los_endpoint_envelope {η c : ℝ} (hη : 0 < η) (hc : 0 < c) (hc' : c ≤ 1 / 2) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, Real.exp ((Real.log X) ^ η) ≤ H →
      Real.exp (-c * Real.sqrt (Real.log H)) ≤ losError c η X ∧
      Real.sqrt H ≤ H * losError c η X ∧ Real.log X ≤ H * losError c η X := by
  have ht := log_pow_div_exp_log_rpow_tendsto_zero (c := 1 / 2) (by norm_num) hη 1
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hX hx
  intro H hH
  have hp := (Real.exp_pos _).trans_le hH
  have hh := Real.log_le_log (Real.exp_pos _) hH
  rw [Real.log_exp] at hh
  have hx' : 0 < Real.log X := by linarith
  have hpow : Real.log X ^ (η / 2) ≤ Real.sqrt (Real.log H) := by
    rw [show η / 2 = η * (1 / 2) by ring, Real.rpow_mul hx'.le, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hh
  have hr : c * Real.log X ^ (η / 2) ≤ 1 / 2 * Real.log H := by
    exact mul_le_mul hc' ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : η / 2 ≤ η)).trans hh)
      (by positivity) (by norm_num)
  unfold losError
  refine ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpow (by linarith)), ?_⟩
  have h1 : Real.sqrt H ≤ H * Real.exp (-c * Real.log X ^ (η / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, ← Real.exp_log hp]
    simp only [Real.log_exp]
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  refine ⟨h1, le_trans ?_ h1⟩
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]
  rw [pow_one, div_lt_one (Real.exp_pos _)] at hX
  exact hX.le.trans (Real.exp_le_exp.mpr (by linarith))

theorem los_interval_normalize {η c K d : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hK : 0 ≤ K) (hd : 0 < d) :
    ∀ᶠ X : ℝ in atTop, ∀ (H J : ℝ) (F : ℝ → ℂ) (N : ℝ → ℝ) (μ : ℂ),
      0 < H → J = (1 + (Real.log X)⁻¹ ^ 2) * H →
      d * (J - H) / Real.log X ≤ N J - N H →
      ‖F H - (N H : ℂ) * μ‖ ≤ K * H * losError c η X →
      ‖F J - (N J : ℂ) * μ‖ ≤ K * J * losError c η X →
      0 < N J - N H ∧
      ‖(F J - F H) / (↑(N J - N H : ℝ) : ℂ) - μ‖ ≤ 3 * K / d * losError (c / 2) η X := by
  have ht := log_pow_div_exp_log_rpow_tendsto_zero (half_pos hc) (half_pos hη) 3
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hX hx
  intro H J F N μ hH hJ hn h0 h1
  have hx' : 0 < Real.log X := by linarith
  have hj : J ≤ 2 * H := by
    rw [hJ]
    apply mul_le_mul_of_nonneg_right _ hH.le
    have hi := inv_le_one_of_one_le₀ hx
    nlinarith [inv_pos.mpr hx']
  have hn' : d * H / (Real.log X) ^ 3 ≤ N J - N H := by
    refine le_trans (le_of_eq ?_) hn
    rw [hJ]
    field_simp
    ring
  have hnpos : 0 < N J - N H := lt_of_lt_of_le (by positivity) hn'
  have hE : (Real.log X) ^ 3 * losError c η X ≤ losError (c / 2) η X := by
    rw [div_lt_one (Real.exp_pos _)] at hX
    unfold losError
    refine (mul_le_mul_of_nonneg_right hX.le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hn0 : (↑(N J - N H : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  refine ⟨hnpos, ?_⟩
  rw [div_sub' hn0, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hnpos, div_le_iff₀ hnpos]
  have hid : F J - F H - (↑(N J - N H : ℝ) : ℂ) * μ =
      F J - (N J : ℂ) * μ - (F H - (N H : ℂ) * μ) := by push_cast; ring
  rw [hid]
  have he : 0 < losError c η X := Real.exp_pos _
  have he' : 0 < losError (c / 2) η X := Real.exp_pos _
  refine (norm_sub_le _ _).trans ((add_le_add h1 h0).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn' (by positivity))
  calc
    _ ≤ 3 * K * H * losError c η X := by
      nlinarith [mul_le_mul_of_nonneg_right hj (mul_nonneg hK he.le)]
    _ = (3 * K / d * ((Real.log X) ^ 3 * losError c η X)) *
        (d * H / (Real.log X) ^ 3) := by field_simp
    _ ≤ _ := by gcongr

end ECPoints.Conductor
#print axioms ECPoints.Conductor.los_endpoint_envelope
#print axioms ECPoints.Conductor.los_interval_normalize
