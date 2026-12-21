import Bridge.PowerThinScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logarithmic rescaling and finitely many missing primes

The constant and the decay exponent are independent of the endpoint. It is
enough for its logarithm to dominate any fixed positive power of log X.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
namespace ECPoints.Exclusion.Sparse
open Filter ECPoints.PowerLocal ECPoints.Curve.Sampling
open ECPoints.Conductor.HaarFinite.Tame

variable {c b η : ℝ}

/-- One logarithmic factor is absorbed by any fixed positive decay gap. -/
theorem log_absorption (hη : 0 < η) (hbc : b < c) :
    ∀ᶠ X : ℝ in atTop, ∀ t ≥ Real.exp ((Real.log X) ^ η),
      Real.exp (-c * Real.sqrt (Real.log t)) * Real.log X ≤
      Real.exp (-b * Real.sqrt (Real.log t)) := by
  have hs : 0 < η * (1 / 2 : ℝ) := by positivity
  have hs' := Real.tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_atTop hs).bound (sub_pos.mpr hbc))
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, hs'] with X hX h
  intro t ht
  have hp := zero_lt_one.trans_le hX
  have hlog : (Real.log X) ^ η ≤ Real.log t := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ht
  have hh : (Real.log X) ^ (η * (1 / 2 : ℝ)) ≤ Real.sqrt (Real.log t) := by
    rw [Real.rpow_mul hp.le,← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg hX),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at h
  have hb := h.trans (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hbc.le))
  calc
    _ = Real.exp (-c * Real.sqrt (Real.log t) + Real.log (Real.log X)) := by
      rw [Real.exp_add, Real.exp_log hp]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem allowance_bound (D M : ℕ) (hbc : b < c) :
    ∀ᶠ X : ℝ in atTop, ∀ t ≥ Selected.lower X,
      (D : ℝ) * (t * Real.exp (-c * Real.sqrt (Real.log t))) + (M : ℝ) ≤
      ((D : ℝ) + (M : ℝ)) * Thin.allowance b X t := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), log_absorption
    (by norm_num : 0 < (1 / 20 : ℝ)) hbc] with X hX h
  intro t ht
  have hp := Real.log_pos hX
  have ht' : 0 ≤ t := (Real.exp_pos _).le.trans ht
  have he : t * Real.exp (-c * Real.sqrt (Real.log t)) ≤ Thin.allowance b X t := by
    apply (le_div_iff₀ hp).2
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h t ht) ht').trans
      ((le_add_of_nonneg_right (Real.sqrt_nonneg t)).trans (le_add_of_nonneg_right hp.le))
  have hm : 1 ≤ Thin.allowance b X t := by
    apply (le_div_iff₀ hp).2
    rw [one_mul]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg ht' (Real.exp_pos _).le)
      (Real.sqrt_nonneg t))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hm)

/-- A single pair of permissible constants for all sufficiently large X. -/
theorem absorb (D M : ℕ) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 2 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ X : ℝ in atTop, ∀ t ≥ Selected.lower X,
        (D : ℝ) * (t * Real.exp (-c * Real.sqrt (Real.log t))) + (M : ℝ) ≤
        K * Thin.allowance b X t := by
  refine ⟨min (c / 2) (1 / 2), lt_min (half_pos hc) (by norm_num), min_le_right _ _,
    (D : ℝ) + (M : ℝ), by positivity, ?_⟩
  exact allowance_bound D M ((min_le_left _ _).trans_lt (half_lt_self hc))

end ECPoints.Exclusion.Sparse

#print axioms ECPoints.Exclusion.Sparse.log_absorption
#print axioms ECPoints.Exclusion.Sparse.allowance_bound
#print axioms ECPoints.Exclusion.Sparse.absorb
