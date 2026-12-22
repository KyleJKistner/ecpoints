import Bridge.PowerReplacementSparseLoss
import Bridge.PowerLOSScale

/-!
# Absorbing higher residue degrees and ramification uniformly

For endpoints above `Selected.lower X`, both √t and log X are eventually
bounded by t exp(−c√(log t)). After rescaling, any fixed smaller positive
exponent suffices, including when c exceeds 1/2.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5600
namespace ECPoints.Exclusion.Sparse
open Filter ECPoints.PowerLocal
open ECPoints.Conductor.HaarFinite.Tame

variable {c b K : ℝ}

theorem ideal_corrections (c : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ t ≥ Selected.lower X,
      Real.log X ≤ Real.sqrt t ∧ Real.sqrt t ≤ t * Real.exp (-c * Real.sqrt (Real.log t)) := by
  have grow : Tendsto (fun t => Real.sqrt (Real.log t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have h : ∀ᶠ t : ℝ in atTop,
      Real.exp (Real.sqrt (Real.log t)) ≤ Real.sqrt t ∧
      Real.sqrt t ≤ t * Real.exp (-c * Real.sqrt (Real.log t)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),grow.eventually_ge_atTop 2,
      grow.eventually_ge_atTop (2*c)] with t ht hs hc
    have hpos := zero_lt_one.trans ht
    have hlog := Real.log_nonneg ht.le
    have he : Real.sqrt t = Real.exp (Real.log t / 2) := by
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hpos,mul_one_div]
    have hu : Real.sqrt (Real.log t) ≤ Real.log t / 2 := by
      nlinarith [Real.sq_sqrt hlog]
    have hv : Real.log t / 2 ≤ Real.log t + -c * Real.sqrt (Real.log t) := by
      nlinarith [Real.sq_sqrt hlog,mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (Real.log t))]
    refine ⟨he.symm ▸ Real.exp_le_exp.mpr hu,?_⟩
    have hf := Real.exp_le_exp.mpr hv
    rw [Real.exp_add,Real.exp_log hpos] at hf
    exact he.trans_le hf
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [Limits.lower_top.eventually_ge_atTop T,
    log_absorption (by norm_num : (0 : ℝ) < 1 / 20) (show (-1 : ℝ) < 0 by norm_num)]
    with X hX he
  intro t ht
  obtain ⟨hs,hu⟩ := hT t (hX.trans ht)
  have hb := he t ht
  norm_num at hb
  exact ⟨hb.trans hs,hu⟩

def idealConstant (K : ℝ) (M : ℕ) : ℝ := K + 1 + 1 / Real.log 2 + 2 * M

theorem idealConstant_nonneg (M : ℕ) (hK : 0 ≤ K) : 0 ≤ idealConstant K M := by
  have h := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold idealConstant
  positivity

theorem ideal_scale (M : ℕ) (hK : 0 ≤ K) (hbc : b < c) :
    ∀ᶠ X : ℝ in atTop, ∀ t ≥ Selected.lower X,
      K * (t * Real.exp (-c * Real.sqrt (Real.log t))) +
        (Real.sqrt t + M + Real.log X / Real.log 2) ≤
      idealConstant K M * Thin.allowance b X t - M := by
  filter_upwards [ideal_corrections c,allowance_bound 1 0 hbc,allowance_bound 0 1 hbc]
    with X corr cost base
  intro t ht
  obtain ⟨hx,hs⟩ := corr t ht
  have ht' := cost t ht
  have one := base t ht
  simp only [Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,zero_add,add_zero] at ht' one
  have hlog := div_le_div_of_nonneg_right (hx.trans (hs.trans ht'))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hm := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℝ) M)
  have hmain := mul_le_mul_of_nonneg_left ht' hK
  unfold idealConstant
  simp only [div_eq_mul_inv] at hlog
  rw [div_eq_mul_inv,one_div]
  linarith

/-- Conversely the exact identity input gives a prime-ideal error of
the same exponential shape even after the allowance is enlarged. -/
theorem reverse_scale (M : ℕ) (hK : 0 ≤ K) (c : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ t ≥ Selected.lower X,
      (K * Thin.allowance c X t - M) + (Real.sqrt t + M + Real.log X / Real.log 2) ≤
      idealConstant (3 * K) 0 * (t * Real.exp (-c * Real.sqrt (Real.log t))) := by
  filter_upwards [ideal_corrections c, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X corr hl
  intro t ht
  obtain ⟨hx,hs⟩ := corr t ht
  let m := t * Real.exp (-c * Real.sqrt (Real.log t))
  have hm : 0 ≤ m := (Real.sqrt_nonneg _).trans hs
  have he : Thin.allowance c X t ≤ 3 * m := by
    have hh : 0 ≤ Real.log X := zero_le_one.trans hl
    change (m + Real.sqrt t + Real.log X) / Real.log X ≤ _
    apply le_trans (div_le_self (by positivity) hl)
    change Real.sqrt t ≤ m at hs
    linarith
  have hlog := div_le_div_of_nonneg_right (hx.trans hs)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hmain := mul_le_mul_of_nonneg_left he hK
  unfold m at hmain
  unfold idealConstant
  simp only [div_eq_mul_inv, Nat.cast_zero] at hlog ⊢
  linarith

end ECPoints.Exclusion.Sparse

#print axioms ECPoints.Exclusion.Sparse.ideal_corrections
#print axioms ECPoints.Exclusion.Sparse.idealConstant_nonneg
#print axioms ECPoints.Exclusion.Sparse.ideal_scale
#print axioms ECPoints.Exclusion.Sparse.reverse_scale
