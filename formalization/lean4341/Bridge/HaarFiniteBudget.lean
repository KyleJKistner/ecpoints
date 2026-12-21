import Bridge.HaarFiniteCutRescale
import Bridge.PowerLocalScale
import Bridge.HaarFiniteSmallEvents

/-!
# A uniform budget for replacing every interval occupant

The ratio of endpoints is set by X = c Y. The sample cut is at Y.
Moving all occupants to the right endpoints still fits that cutoff
except on a set of probability tending to zero.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Function Filter
open scoped Classical Topology


theorem scale_pair {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ Y in atTop, scale (c * Y) ^ 2 ≤ 4 * scale Y ^ 2 := by
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have tc : Tendsto (fun Y : ℝ => c * Y) atTop atTop :=
    tendsto_id.const_mul_atTop hc'
  have hr := (Scale.ratio hc').comp tc
  filter_upwards [hr.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    (scale_top.comp tc).eventually_gt_atTop 0] with Y h hX
  change 0 < scale (c * Y) at hX
  change 1 / 2 < scale (c * Y / c) / scale (c * Y) at h
  rw [mul_div_cancel_left₀ _ hc'.ne',lt_div_iff₀ hX] at h
  have hu : scale (c * Y) ≤ 2 * scale Y := by linarith
  calc
    _ ≤ (2 * scale Y) ^ 2 := pow_le_pow_left₀ hX.le hu 2
    _ = _ := by ring

theorem endpoint_budget {X Y : ℝ} (hY : 1 < Y) (hYX : Y ≤ X)
    (hu : scale X ^ 2 ≤ 4 * scale Y ^ 2) {m : ℕ}
    (hω : (m.primeFactors.card : ℝ) ≤ scale X ^ 2)
    (hm : (m : ℝ) ≤ Y / (1 + (Real.log Y)⁻¹ ^ 2) ^ (4 * scale Y ^ 2)) :
    (m : ℝ) * (1 + (Real.log X)⁻¹ ^ 2) ^ m.primeFactors.card ≤ Y := by
  have hl := Real.log_pos hY
  have hxl := Real.log_le_log (zero_lt_one.trans hY) hYX
  have hi : (Real.log X)⁻¹ ≤ (Real.log Y)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hl hxl
  have hr : (1 + (Real.log X)⁻¹ ^ 2) ≤ 1 + (Real.log Y)⁻¹ ^ 2 :=
    add_le_add_right (pow_le_pow_left₀ (inv_nonneg.mpr (hl.le.trans hxl)) hi 2) _
  have hb : 1 ≤ 1 + (Real.log Y)⁻¹ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hr' : 0 ≤ 1 + (Real.log X)⁻¹ ^ 2 := by positivity
  apply le_trans _ ((le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hb) _)).mp hm)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  refine (pow_le_pow_left₀ hr' hr m.primeFactors.card).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hb (hω.trans hu)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.scale_pair
#print axioms ECPoints.Conductor.HaarFinite.Tame.endpoint_budget
