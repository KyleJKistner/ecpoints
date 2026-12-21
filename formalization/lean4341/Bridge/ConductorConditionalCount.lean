import Bridge.ConductorConditionalInterval

/-! Extract the interval count from the two endpoint errors against a main term.
For a weighted prime sum and the prime count we use the same main term. -/
namespace ECPoints.Conductor
open Filter Topology

theorem los_count_lower {η c K d : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hK : 0 ≤ K) (hd : 0 < d) :
    ∀ᶠ X : ℝ in atTop, ∀ (H J : ℝ) (M N : ℝ → ℝ),
      0 < H → J = (1 + (Real.log X)⁻¹ ^ 2) * H →
      d * (J - H) / Real.log X ≤ M J - M H →
      |N H - M H| ≤ K * H * losError c η X →
      |N J - M J| ≤ K * J * losError c η X →
      (d / 2) * (J - H) / Real.log X ≤ N J - N H := by
  have ht : Tendsto (fun X => 3 * K / d * losError (c / 2) η X) atTop (𝓝 0) := by
    simpa only [losError, pow_zero, one_div, ← Real.exp_neg, neg_mul, mul_zero] using
      (log_pow_div_exp_log_rpow_tendsto_zero (half_pos hc) (half_pos hη) 0).const_mul (3 * K / d)
  filter_upwards [los_interval_normalize hη hc hK hd,
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with X hn hx
  intro H J M N hH hJ hm h0 h1
  obtain ⟨hm', he⟩ := hn H J (fun t => (N t : ℂ)) M 1 hH hJ hm
    (by simpa only [mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h0)
    (by simpa only [mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h1)
  rw [← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at he
  have hhalf : 1 / 2 ≤ (N J - N H) / (M J - M H) := by
    linarith [(abs_le.mp (he.trans hx.le)).1]
  refine le_trans ?_ ((le_div_iff₀ hm').mp hhalf)
  convert mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
  ring

theorem los_centered_bound {F μ : ℂ} {N M e : ℝ} (hμ : ‖μ‖ ≤ 1)
    (hF : ‖F - (M : ℂ) * μ‖ ≤ e) (hN : |N - M| ≤ e) :
    ‖F - (N : ℂ) * μ‖ ≤ 2 * e := by
  rw [show F - (N : ℂ) * μ = F - (M : ℂ) * μ - (↑(N - M : ℝ) : ℂ) * μ by push_cast; ring,
    two_mul]
  refine (norm_sub_le _ _).trans (add_le_add hF ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hμ).trans hN

theorem los_from_endpoints {η c K d : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hK : 0 ≤ K) (hd : 0 < d) :
    ∀ᶠ X : ℝ in atTop, ∀ (H J : ℝ) (M N : ℝ → ℝ) (F : ℝ → ℂ) (μ : ℂ),
      0 < H → J = (1 + (Real.log X)⁻¹ ^ 2) * H → ‖μ‖ ≤ 1 →
      d * (J - H) / Real.log X ≤ M J - M H →
      |N H - M H| ≤ K * H * losError c η X →
      |N J - M J| ≤ K * J * losError c η X →
      ‖F H - (M H : ℂ) * μ‖ ≤ K * H * losError c η X →
      ‖F J - (M J : ℂ) * μ‖ ≤ K * J * losError c η X →
      0 < N J - N H ∧
      ‖(F J - F H) / (↑(N J - N H : ℝ) : ℂ) - μ‖ ≤
        3 * (2 * K) / (d / 2) * losError (c / 2) η X := by
  filter_upwards [los_count_lower hη hc hK hd,
    los_interval_normalize hη hc (mul_nonneg zero_le_two hK) (half_pos hd)] with X hn h
  intro H J M N F μ hH hJ hμ hm h0 h1 hF hG
  apply h H J F N μ hH hJ (hn H J M N hH hJ hm h0 h1)
  · exact (los_centered_bound hμ hF h0).trans (by apply le_of_eq; ring)
  · exact (los_centered_bound hμ hG h1).trans (by apply le_of_eq; ring)

end ECPoints.Conductor
#print axioms ECPoints.Conductor.los_from_endpoints
