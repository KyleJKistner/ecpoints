import Bridge.ConductorConditionalSampling

/-!
# Uniform differencing of scaled real counts with arbitrary common center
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

/-- Either endpoint estimate can be used with an arbitrary common center.
The only constraint on its variation is the indicated interval growth. -/
theorem normalize (hc : 0 < c) (hc' : c ≤ 1/2) (hM : 0 ≤ M) (hγ : 0 < γ) :
    ∀ᶠ X : ℝ in atTop, ∀ (H J : ℝ) (μ F : ℝ → ℝ) (β : ℝ),
      Real.exp ((Real.log X)^η₀) ≤ H → J = (1+(Real.log X)⁻¹ ^ 2) * H →
      γ * (J-H) / Real.log X ≤ μ J - μ H →
      (∀ t ∈ ({H,J} : Finset ℝ), |F t - μ t * β| ≤ M * endpointLoss c X t) →
      0 < μ J - μ H ∧
      |(F J - F H)/(μ J - μ H) - β| ≤ 3 * (3*M) / γ * losError (c / 2) η₀ X := by
  have hη : 0 < η₀ := by norm_num
  filter_upwards [los_endpoint_envelope hη hc hc',
    los_interval_normalize hη hc (show 0 ≤ 3*M by positivity) hγ] with X env norm
  intro H J μ F β low hJ growth err
  have hp := (Real.exp_pos _).trans_le low
  have hj : H ≤ J := by rw [hJ]; nlinarith [mul_nonneg (sq_nonneg (Real.log X)⁻¹) hp.le]
  have h (t : ℝ) (ht : t ∈ ({H,J} : Finset ℝ)) (hle : H ≤ t) :
      ‖(F t : ℂ) - (μ t : ℂ) * (β : ℂ)‖ ≤ 3 * M * t * losError c η₀ X := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨h₁,h₂,h₃⟩ := env t (low.trans hle)
    refine (err t ht).trans ?_
    have h₄ := mul_le_mul_of_nonneg_left h₁ (hp.le.trans hle)
    unfold endpointLoss
    linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₄ h₂) h₃) hM]
  obtain ⟨pos,lower⟩ := norm H J (fun t => F t) μ β hp hJ growth
    (h H (by simp) le_rfl) (h J (by simp) hj)
  refine ⟨pos,?_⟩
  rw [← Complex.ofReal_sub,← Complex.ofReal_div,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at lower
  exact lower

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.normalize
