import Bridge.ConductorBadFields

/-! Conditional sampling after Fourier inversion (abelian.tex, lines 313–328).
The two absolute error estimates are inputs, as is the group-side feasibility bound. -/
namespace ECPoints.Conductor
open Filter Topology

theorem bounded_test_mass {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, (w i : ℂ) * f i‖ ≤ ∑ i ∈ s, w i := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  exact mul_le_of_le_one_right (hw i hi) (hf i hi)

theorem fourier_absolute_error {ι : Type*} (s : Finset ι) (w f g : ι → ℂ) {e : ℝ}
    (he : 0 ≤ e) (hw : ∑ i ∈ s, ‖w i‖ ≤ 1) (hf : ∀ i ∈ s, ‖f i - g i‖ ≤ e) :
    ‖(∑ i ∈ s, w i * f i) - ∑ i ∈ s, w i * g i‖ ≤ e := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ i ∈ s, ‖w i‖ * e) ?_ ?_)
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)
  · rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left he hw

theorem conditional_ratio_bound {a A : ℂ} {b B L e : ℝ}
    (hA : ‖A‖ ≤ B) (ha : ‖a - A‖ ≤ e) (hb : |b - B| ≤ e)
    (hL : 0 < L) (hB : 1 ≤ L * B) (hs : L * e ≤ 1 / 2) :
    0 < b ∧ ‖a / (b : ℂ) - A / (B : ℂ)‖ ≤ 4 * L * e := by
  have hBp : 0 < B := pos_of_mul_pos_right (by linarith : 0 < L * B) hL.le
  have hhalf : 1 / 2 ≤ L * b := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hL.le]
  have hbp := pos_of_mul_pos_right (by linarith : 0 < L * b) hL.le
  refine ⟨hbp, ?_⟩
  have htest : ‖A / (B : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBp]
    exact (div_le_one hBp).mpr hA
  apply le_of_mul_le_mul_left _ hbp
  have hid : (b : ℂ) * (a / b - A / B) = a - A - (↑(b - B : ℝ) : ℂ) * (A / B) := by
    push_cast
    have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hbp.ne'
    have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast hBp.ne'
    field_simp
    ring
  calc
    _ = ‖(b : ℂ) * (a / b - A / B)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbp]
    _ ≤ e + e := by
      rw [hid]
      refine (norm_sub_le _ _).trans (add_le_add ha ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) htest).trans hb
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hhalf ((norm_nonneg _).trans ha)]

noncomputable def vectorBudget (p C : ℝ) (k : ℕ) (X : ℝ) : ℝ :=
  p ^ ((k : ℝ) * ((Real.log (Real.log X)) ^ 2 + C))

noncomputable def losError (c η X : ℝ) : ℝ :=
  Real.exp (-c * (Real.log X) ^ (η / 2))

theorem support_le_vectorBudget {p C X : ℝ} {k n : ℕ} (hp : 1 ≤ p)
    (hn : (n : ℝ) ≤ (Real.log (Real.log X)) ^ 2 + C) :
    p ^ (k * n) ≤ vectorBudget p C k X := by
  rw [← Real.rpow_natCast, Nat.cast_mul]
  unfold vectorBudget
  exact Real.rpow_le_rpow_of_exponent_le hp (mul_le_mul_of_nonneg_left hn (by positivity))

theorem conditional_sampling_uniform {D p C c η K : ℝ} (hD : 0 < D) (hp : 1 ≤ p)
    (hc : 0 < c) (hη : 0 < η) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (a A : ℂ) (b B : ℝ), ‖A‖ ≤ B →
      ‖a - A‖ ≤ K * losError c η X → |b - B| ≤ K * losError c η X →
      1 ≤ D * vectorBudget p C k X * B →
      0 < b ∧ ‖a / (b : ℂ) - A / (B : ℂ)‖ * (Real.log (Real.log X)) ^ 2 < δ := by
  have ht (m : ℕ) : Tendsto (fun X : ℝ =>
      D * vectorBudget p C k X * losError c η X * (Real.log (Real.log X)) ^ m)
      atTop (𝓝 0) := fourier_denom_absorbs_exp_error hD hp hc hη k m
  have hsmall := ((ht 0).mul_const K).eventually (gt_mem_nhds
    (by simp : (0 : ℝ) * K < 1 / 2))
  have hlim := ((ht 2).mul_const (4 * K)).eventually (gt_mem_nhds
    (by simpa using hδ : (0 : ℝ) * (4 * K) < δ))
  filter_upwards [hsmall, hlim] with X hs hl
  intro a A b B hA ha hb hB
  have hL : 0 < D * vectorBudget p C k X := by
    unfold vectorBudget
    have : 0 < p := by linarith
    positivity
  simp only [pow_zero, mul_one] at hs hl
  obtain ⟨hb', he⟩ := conditional_ratio_bound hA ha hb hL hB (by linarith)
  exact ⟨hb', lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (by linarith)⟩

end ECPoints.Conductor
#print axioms ECPoints.Conductor.conditional_sampling_uniform
#print axioms ECPoints.Conductor.fourier_absolute_error
#print axioms ECPoints.Conductor.bounded_test_mass
