import Bridge.ConductorConditionalInterval
import Bridge.PowerLOSClass

/-!
# Uniform cost of growing Kummer labels and clean-window omissions
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.TrialBudget
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic

open ECPoints.PowerLocal ECPoints.Exclusion
open Filter Topology
open scoped Topology


/-- Four logarithms pay for the relative grid width and the lower
bound on prime density. The number of labels is allowed to grow like
any fixed multiple of the square of log log X. -/
theorem absorb (p : Nat.Primes) (g : ℕ) {C K c : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℕ,
      (b : ℝ) ≤ (Real.log (Real.log X)) ^ 2 + C →
      K * (p.val:ℝ) ^ (g*b) * losError c (1/20) X ≤ 1/(Real.log X)^4 := by
  have hp : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_lt.le
  have hη : 0 < (1/20:ℝ) := by norm_num
  have ht : Tendsto (fun X : ℝ =>
      (K+1) * vectorBudget p.val C g X * losError (c/2) (1/20) X *
        (Real.log (Real.log X)) ^ 0) atTop (𝓝 0) :=
    fourier_denom_absorbs_exp_error (by linarith : 0 < K+1) hp (half_pos hc) hη g 0
  have hl := log_pow_div_exp_log_rpow_tendsto_zero (half_pos hc) (half_pos hη) 4
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    hl.eventually (gt_mem_nhds zero_lt_one),Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with X h h' hx
  intro b hb
  rw [div_lt_one (Real.exp_pos _)] at h'
  rw [pow_zero,mul_one] at h
  have he : losError c (1/20) X * (Real.log X)^4 ≤ losError (c/2) (1/20) X := by
    unfold losError
    refine (mul_le_mul_of_nonneg_left h'.le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    exact le_of_eq (by ring)
  rw [le_div_iff₀ (by positivity : 0 < (Real.log X)^4),mul_assoc (_*_) (losError _ _ _)]
  exact (mul_le_mul (mul_le_mul (by linarith : K ≤ K+1)
    (support_le_vectorBudget hp hb) (by positivity) (by linarith)) he
    ((mul_nonneg (Real.exp_pos _).le (by positivity))) (by unfold vectorBudget; positivity)).trans h.le

variable {D : ℕ} (W : RationalLaw D)

def effective : ℝ := min W.c (1/2)

theorem effective_pos : 0 < effective W := lt_min W.c_pos (by norm_num)

theorem endpoint :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, Selected.lower X ≤ H →
      W.error H ≤ (D:ℝ) * (H * losError (effective W) (1/20) X) ∧
      Real.log X ≤ H * losError (effective W) (1/20) X := by
  filter_upwards [los_endpoint_envelope (by norm_num : 0 < (1/20:ℝ))
    (effective_pos W) (min_le_right _ _)] with X h
  intro H hH
  obtain ⟨hm,_,hr⟩ := h H hH
  have pos : 0 < H := (Real.exp_pos _).trans_le hH
  refine ⟨?_,hr⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg D)
  apply mul_le_mul_of_nonneg_left _ pos.le
  refine le_trans (Real.exp_le_exp.mpr ?_) hm
  exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.sqrt_nonneg _)

#print axioms absorb
#print axioms endpoint

end ECPoints.Conductor.HaarFinite.TrialBudget
