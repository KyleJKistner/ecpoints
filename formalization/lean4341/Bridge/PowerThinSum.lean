import Bridge.PowerThinMass

/-!
# The total reciprocal mass of all discarded intervals

The proof includes the case when there are no complete intervals.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Function Filter
open scoped Classical Topology

namespace Thin

variable {X : ℝ}

theorem total_log (hx : 1 < X) :
    (∑ i ∈ Intervals.indices X, (Real.log (b X i) - Real.log (a X i))) ≤ Real.log X := by
  let n := geomCount (Selected.lower X) (X ^ (1 / 4 : ℝ)) ((Real.log X)⁻¹ ^ 2)
  change (∑ i ∈ Finset.range n, (Real.log (a X (i+1)) - Real.log (a X i))) ≤ _
  rw [Finset.sum_range_sub (fun i => Real.log (a X i))]
  cases he : n with
  | zero => exact (sub_self _).le.trans (Real.log_pos hx).le
  | succ j =>
    have hm : j ∈ Intervals.indices X := Finset.mem_range.mpr (show j < n by omega)
    obtain ⟨_,ho,hb,hu⟩ := Replacement.Split.endpoints hx hm
    have lo : 1 < a X 0 := by
      have h := Real.log_pos hx
      simpa only [a,Intervals.a,geomEnd,pow_zero,mul_one] using
        (show 1 < Selected.lower X from Real.one_lt_exp_iff.mpr (by positivity))
    exact (sub_le_self _ (Real.log_pos lo).le).trans
      (Real.log_le_log ((zero_lt_one.trans ho).trans_le hb) hu)

theorem reciprocal (hx : 1 < X) (hl : 1 ≤ Real.log X) :
    (∑ i ∈ Intervals.indices X, ∑ q ∈ light X i, (q.val : ℝ)⁻¹) ≤ 2 / Real.log X := by
  apply (Finset.sum_le_sum (fun _ hi => light_bound hx hl hi)).trans
  rw [← Finset.sum_div, ← Finset.mul_sum]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (total_log hx) (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg _)).trans
  have h := Real.log_pos hx
  exact le_of_eq (by field_simp)

end Thin
end ECPoints.Conductor.HaarFinite.Tame
#print axioms ECPoints.Conductor.HaarFinite.Tame.Thin.reciprocal
