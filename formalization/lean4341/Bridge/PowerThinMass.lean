import Bridge.ProcyclicPrimeCount
import Bridge.PowerReplacementPrefixMass

/-!
# Intervals with few primes have small total reciprocal mass

For a geometric interval (a,b] keep it when its prime count is at
least (b-a)/log² X. Summing the discarded reciprocal weights
telescopes after bounding (b-a)/a by twice the logarithmic increment.
No prime number theorem or equidistribution is used here.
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

abbrev a := Intervals.a
abbrev b := Intervals.b

def enough (X : ℝ) (i : ℕ) : Prop :=
  (b X i - a X i) / (Real.log X) ^ 2 ≤ primeMass (b X i) - primeMass (a X i)

def light (X : ℝ) (i : ℕ) : PrimeSet :=
  if enough X i then ∅ else rationalBelow (b X i) \ rationalBelow (a X i)

variable {X : ℝ} {i : ℕ}

theorem mem_light (hx : 1 < X) (hi : i ∈ Intervals.indices X) (q : Nat.Primes) :
    q ∈ light X i ↔ ¬ enough X i ∧ Box.interval X i q := by
  obtain ⟨_,ho,hab,_⟩ := Replacement.Split.endpoints hx hi
  have ha := (zero_lt_one.trans ho).le
  by_cases h : enough X i
  · simp [light,h]
  rw [light, ite_eq_right h, Finset.mem_sdiff,mem_rationalBelow q (ha.trans hab),
    mem_rationalBelow q ha, not_le, and_iff_right h, and_comm]
  rfl

theorem log_increment {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) (h : v ≤ 2 * u) :
    (v-u)/u ≤ 2 * (Real.log v - Real.log u) := by
  have hp := hu.trans_le hv
  have hi := Real.one_sub_inv_le_log_of_pos (div_pos hp hu)
  rw [Real.log_div hp.ne' hu.ne', inv_div] at hi
  have lo : 0 ≤ Real.log v - Real.log u := sub_nonneg.mpr (Real.log_le_log hu hv)
  have hl : v-u ≤ (Real.log v - Real.log u) * v := by
    apply (div_le_iff₀ hp).mp
    rw [sub_div,div_self hp.ne']
    exact hi
  exact (div_le_iff₀ hu).mpr
    (hl.trans (by nlinarith [mul_le_mul_of_nonneg_left h lo]))

theorem light_bound (hx : 1 < X) (hl : 1 ≤ Real.log X) (hi : i ∈ Intervals.indices X) :
    (∑ q ∈ light X i, (q.val : ℝ)⁻¹) ≤
      2 * (Real.log (b X i) - Real.log (a X i)) / (Real.log X)^2 := by
  obtain ⟨_,ho,hab,_⟩ := Replacement.Split.endpoints hx hi
  have ha : 0 < a X i := zero_lt_one.trans ho
  have hb : b X i ≤ 2 * a X i := by
    rw [b, Intervals.b, Intervals.a, geomEnd_succ]
    apply mul_le_mul_of_nonneg_right _ ha.le
    have h := inv_le_one_of_one_le₀ hl
    nlinarith [inv_pos.mpr (Real.log_pos hx)]
  have hc : ((light X i).card : ℝ) ≤ (b X i - a X i) / (Real.log X)^2 := by
    by_cases h : enough X i
    · rw [light,ite_eq_left h,Finset.card_empty,Nat.cast_zero]
      exact div_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)
    rw [light,ite_eq_right h,← primeMass_diff hab]
    exact (lt_of_not_ge h).le
  calc
    _ ≤ ∑ _q ∈ light X i, (a X i)⁻¹ := by
      apply Finset.sum_le_sum
      intro q hq
      simpa only [one_div] using
        one_div_le_one_div_of_le ha ((mem_light hx hi q).mp hq).2.1.le
    _ = (light X i).card / a X i := by rw [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ _ := by
      refine (div_le_div_of_nonneg_right hc ha.le).trans ?_
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (log_increment ha hab hb) (sq_nonneg _)

end Thin
end ECPoints.Conductor.HaarFinite.Tame
#print axioms ECPoints.Conductor.HaarFinite.Tame.Thin.light_bound
