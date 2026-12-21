import Bridge.ConductorConditionalSampling
import Bridge.ProcyclicLogIncrement

/-!
# A common rational normalization for all split-prime counts

Both endpoint errors are measured before differencing. One rational
approximation to the logarithmic integral increment works for every
field, even when the field is chosen after the interval.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ECPoints.Conductor
open Filter Topology ECPoints.Curve.Sampling

/-- A choice independent of the fields tested on the interval. -/
def rationalBase (m : ℝ) : ℚ :=
  if h : 0 < m then
    Classical.choose (exists_rat_btwn (by linarith : 99 / 100 * m < m))
  else 0

theorem rationalBase_spec {m : ℝ} (h : 0 < m) :
    99 / 100 * m < (rationalBase m : ℝ) ∧ (rationalBase m : ℝ) < m := by
  rw [rationalBase, dite_eq_left h]
  exact Classical.choose_spec (exists_rat_btwn (by linarith : 99 / 100 * m < m))

theorem rationalBase_error {m : ℝ} {q : ℚ} (hm : 0 < m)
    (he : |(q : ℝ) / m - 1| ≤ 1 / 50) :
    |q - rationalBase m| ≤ 4 / 49 * rationalBase m := by
  obtain ⟨h₀,h₁⟩ := rationalBase_spec hm
  have hl : 49 / 50 * m ≤ (q : ℝ) :=
    (le_div_iff₀ hm).mp (by linarith [(abs_le.mp he).1])
  have hu : (q : ℝ) ≤ 51 / 50 * m :=
    (div_le_iff₀ hm).mp (by linarith [(abs_le.mp he).2])
  apply abs_le.mpr
  constructor
  · have h : -(4 / 49 * (rationalBase m : ℝ)) ≤ (q : ℝ) - rationalBase m := by linarith
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact h
  · have h : (q : ℝ) - rationalBase m ≤ 4 / 49 * (rationalBase m : ℝ) := by linarith
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact h

/-- No uniform family of errors is needed away from the two endpoints. -/
theorem ratio_from_endpoints {η c K : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hc' : c ≤ 1 / 2) (hK : 0 ≤ K) :
    ∀ᶠ X : ℝ in atTop, ∀ (H J : ℝ) (N M : ℝ → ℝ),
      Real.exp ((Real.log X) ^ η) ≤ H →
      J = (1 + (Real.log X)⁻¹ ^ 2) * H →
      (J - H) / Real.log X ≤ M J - M H →
      (∀ t ∈ ({H, J} : Set ℝ), |N t - M t| ≤ K * endpointLoss c X t) →
      0 < M J - M H ∧ |(N J - N H) / (M J - M H) - 1| ≤ 1 / 50 := by
  have hK' : 0 ≤ 3 * K := by positivity
  have ht : Tendsto (fun X => 3 * (3 * K) / 1 * losError (c / 2) η X) atTop (𝓝 0) := by
    simpa only [losError, pow_zero, one_div, ← Real.exp_neg, neg_mul, mul_zero] using
      (log_pow_div_exp_log_rpow_tendsto_zero (half_pos hc) (half_pos hη) 0).const_mul
        (3 * (3 * K) / 1)
  filter_upwards [los_endpoint_envelope hη hc hc', los_interval_normalize hη hc hK' zero_lt_one,
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 50))] with X henv hn hx
  intro H J N M hl hj hg herr
  have hp := (Real.exp_pos _).trans_le hl
  have hj' : H ≤ J := by rw [hj]; nlinarith [mul_nonneg (sq_nonneg (Real.log X)⁻¹) hp.le]
  have bound (t : ℝ) (ht : t ∈ ({H, J} : Set ℝ)) (ho' : H ≤ t) :
      ‖(N t : ℂ) - (M t : ℂ) * 1‖ ≤ 3 * K * t * losError c η X := by
    rw [mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply (herr t ht).trans
    obtain ⟨h₁,h₂,h₃⟩ := henv t (hl.trans ho')
    have h₄ := mul_le_mul_of_nonneg_left h₁ (hp.le.trans ho')
    unfold endpointLoss
    linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₄ h₂) h₃) hK]
  obtain ⟨hm,he⟩ := hn H J (fun t => (N t : ℂ)) M 1 hp hj
    (by rw [one_mul]; exact hg)
    (bound H (by simp) le_rfl) (bound J (by simp) hj')
  rw [← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at he
  exact ⟨hm,he.trans hx.le⟩

theorem logMass_from_endpoints {η c K : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hc' : c ≤ 1 / 2) (hK : 0 ≤ K) :
    ∀ᶠ X : ℝ in atTop, ∀ (H J : ℝ) (N : ℝ → ℝ) (q : ℚ),
      Real.exp ((Real.log X) ^ η) ≤ H → 1 < H →
      J = (1 + (Real.log X)⁻¹ ^ 2) * H → J ≤ X →
      N J - N H = (q : ℝ) →
      (∀ t ∈ ({H, J} : Set ℝ), |N t - primeMain t| ≤ K * endpointLoss c X t) →
      |q - rationalBase (primeMain J - primeMain H)| ≤
        4 / 49 * rationalBase (primeMain J - primeMain H) := by
  filter_upwards [ratio_from_endpoints hη hc hc' hK] with X hx
  intro H J N q hl ho hj hu hq herr
  have hp := zero_lt_one.trans ho
  have hj' : H ≤ J := by rw [hj]; nlinarith [mul_nonneg (sq_nonneg (Real.log X)⁻¹) hp.le]
  obtain ⟨hm,he⟩ := hx H J N primeMain hl hj (prime_increment ho hj' hu) herr
  rw [hq] at he
  exact rationalBase_error hm he

end ECPoints.Conductor
#print axioms ECPoints.Conductor.logMass_from_endpoints
