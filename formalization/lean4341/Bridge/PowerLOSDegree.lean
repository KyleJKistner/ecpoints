import Bridge.PowerLOSScale

/-!
# The geometric grid dominates any fixed power of the log discriminant
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

namespace ECPoints.Exclusion
open Filter
open scoped Topology Classical
open ECPoints.Conductor ECPoints.PowerLocal
namespace Limits

theorem test_field {D B : ℕ} (hd : 0 < D) (hb : 0 < B) (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, Selected.lower X ≤ t →
      ∀ P d : ℕ, (P : ℝ) ≤ X^2 → 0 < d → d ≤ B * P^D →
        (Real.log (3 * d))^A < t := by
  have hp : 0 < (D : ℝ) := Nat.cast_pos.mpr hd
  have hc : 0 < 3 * (B : ℝ) := by positivity
  have ht := los_endpoint_dominates_log_disc_pow hc hp
    (by norm_num : (0 : ℝ) < 1 / 20) A
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0 : ℝ)]
    with X h hx
  rw [div_lt_one (Real.exp_pos _)] at h
  intro t hl P d hP h1 h2
  have hm : 3 * (d : ℝ) ≤ 3 * (B : ℝ) * X ^ (2 * (D : ℝ)) := by
    rw [Real.rpow_mul hx.le,Real.rpow_two,Real.rpow_natCast,mul_assoc]
    have h2' : (d : ℝ) ≤ B * (P : ℝ)^D := by exact_mod_cast h2
    exact mul_le_mul_of_nonneg_left
      (h2'.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg P) hP _) (Nat.cast_nonneg B))) (by norm_num)
  have ho : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
  exact ((pow_le_pow_left₀ (Real.log_nonneg (by linarith))
    (Real.log_le_log (by positivity) hm) A).trans_lt h).trans_le hl

end Limits
end ECPoints.Exclusion
#print axioms ECPoints.Exclusion.Limits.test_field
