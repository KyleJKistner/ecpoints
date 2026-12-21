import Bridge.ConductorConditional

/-! Width-zero randomization, abelian.tex lines 351–365 and image-removal.tex lines 124–145.
The group law may be any joint law. Identifying its conditional law with independent
uniform coordinates is a separate arithmetic step. -/
namespace ECPoints.Conductor
open Filter Topology

theorem width_tv_bound {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    {b B e : ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) (hb : ∑ i ∈ s, u i = b)
    (hB : ∑ i ∈ s, v i = B) (he : ∀ i ∈ s, |u i - v i| ≤ e)
    (hs : s.card * e < B) (hBp : 0 < B) :
    0 < b ∧ (∑ i ∈ s, |u i / b - v i / B|) / 2 ≤ s.card * e / B := by
  have hd : |b - B| ≤ s.card * e := by
    rw [← hb, ← hB, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum he
  have hbp : 0 < b := by linarith [(abs_le.mp hd).1]
  refine ⟨hbp, (le_div_iff₀ hBp).mpr ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ s, (e + u i / b * (s.card * e)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [show |u i / b - v i / B| * B = |(u i / b - v i / B) * B| by rw [abs_mul, abs_of_pos hBp]]
      have hid : (u i / b - v i / B) * B = u i - v i - u i / b * (b - B) := by
        field_simp
        ring
      rw [hid]
      refine (abs_sub _ _).trans (add_le_add (he i hi) ?_)
      have hi' := div_nonneg (hu i hi) hbp.le
      rw [abs_mul, abs_of_nonneg hi']
      exact mul_le_mul_of_nonneg_left hd hi'
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hb, div_self hbp.ne',
        Finset.sum_const, nsmul_eq_mul]
      ring

theorem width_tv_uniform {ι : Type*} {β p C c η K : ℝ} (hβ : 0 < β) (hp : 1 ≤ p)
    (hc : 0 < c) (hη : 0 < η) (hK : 0 ≤ K) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : Finset ι) (u v : ι → ℝ) (b B : ℝ),
      (s.card : ℝ) ≤ vectorBudget p C k X → β ≤ B →
      (∀ i ∈ s, 0 ≤ u i) → ∑ i ∈ s, u i = b → ∑ i ∈ s, v i = B →
      (∀ i ∈ s, |u i - v i| ≤ K * losError c η X) →
      0 < b ∧ (∑ i ∈ s, |u i / b - v i / B|) / 2 < δ := by
  have ht : Tendsto (fun X => vectorBudget p C k X * (K * losError c η X)) atTop (𝓝 0) := by
    simpa only [vectorBudget, losError, pow_zero, mul_one, one_mul, mul_assoc, mul_left_comm, mul_zero]
      using (fourier_denom_absorbs_exp_error (C_0 := C) zero_lt_one hp hc hη k 0).const_mul K
  filter_upwards [ht.eventually (gt_mem_nhds hβ),
    ht.eventually (gt_mem_nhds (mul_pos hδ hβ))] with X h1 h2
  intro s u v b B hs hB hu hb hv he
  have hle := mul_le_mul_of_nonneg_right hs (mul_nonneg hK (Real.exp_pos _).le :
    0 ≤ K * losError c η X)
  have hBp := hβ.trans_le hB
  obtain ⟨hb', htv⟩ := width_tv_bound s u v hu hb hv he ((hle.trans_lt h1).trans_le hB) hBp
  exact ⟨hb', htv.trans_lt ((div_lt_iff₀ hBp).mpr
    ((hle.trans_lt h2).trans_le (mul_le_mul_of_nonneg_left hB hδ.le)))⟩

end ECPoints.Conductor
#print axioms ECPoints.Conductor.width_tv_uniform
