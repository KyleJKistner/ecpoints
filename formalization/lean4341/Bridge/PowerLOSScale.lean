import Bridge.ConductorBadFields
import Bridge.PowerLocalSelected

/-!
# Verifying the two discriminant thresholds

Only the test field needs the polynomial discriminant bound. Bad
subfields are screened at the smaller exponential cutoff.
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

def threshold (X : ℝ) : ℕ := ⌊Real.exp ((Real.log X) ^ ((1 / 20 : ℝ) / 3))⌋₊

theorem threshold_top : Tendsto threshold atTop atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 / 20 : ℝ) / 3)).comp
    Real.tendsto_log_atTop
  exact tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp h)

theorem lower_top : Tendsto Selected.lower atTop atTop :=
  Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp Real.tendsto_log_atTop)

theorem subfield {C : ℝ} (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, Selected.lower X ≤ t →
      ∀ d : ℕ, 0 < d → d < threshold X →
        C * Real.log (3 * d) ^ 2 ≤ Real.log t := by
  obtain ⟨E,hE,h⟩ := los_small_bad_disc_ratio_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 20)
  have ht : Tendsto (fun X => C * E X) atTop (𝓝 0) := by
    simpa only [mul_zero] using hE.const_mul C
  filter_upwards [h,ht.eventually (gt_mem_nhds zero_lt_one),
    lower_top.eventually_gt_atTop 1] with X hx hce hl
  intro t hlow d hd hd'
  have hpos := Real.log_pos (hl.trans_le hlow)
  have he := hx d t (by exact_mod_cast hd)
    ((Nat.cast_le.mpr hd'.le).trans (Nat.floor_le (Real.exp_pos _).le)) hlow
  have hb := (mul_le_mul_of_nonneg_left he hc.le).trans hce.le
  rw [← mul_div_assoc,div_le_iff₀ hpos,one_mul] at hb
  exact hb

end Limits
end ECPoints.Exclusion
#print axioms ECPoints.Exclusion.Limits.threshold_top
#print axioms ECPoints.Exclusion.Limits.subfield
