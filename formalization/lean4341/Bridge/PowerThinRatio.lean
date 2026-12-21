import Bridge.PowerThinScale
import Bridge.PowerReplacementLogMass

/-!
# Relative split counts with the empirical prime denominator

A retained interval has enough primes for the error after endpoint
subtraction. A single prime count normalizes all the fields tested.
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

open ECPoints.PowerLocal.Replacement
open ECPoints.Curve.Sampling

def reference (X : ℝ) (i : ℕ) : ℚ :=
  rationalBase (primeMass (b X i) - primeMass (a X i))

theorem relative {c K : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2) (hK : 0 ≤ K) :
    ∀ᶠ X : ℝ in atTop, ∀ i ∈ Intervals.indices X, enough X i →
    ∀ (N : ℝ → ℝ) (q : ℚ),
      N (b X i) - N (a X i) = (q : ℝ) →
      (∀ t ∈ ({a X i,b X i} : Finset ℝ), |N t - primeMass t| ≤ K * allowance c X t) →
      |q - reference X i| ≤ 4 / 49 * reference X i := by
  filter_upwards [ratio_from_endpoints (by norm_num : (0 : ℝ) < 1 / 20) hc hc' hK,
    eventually_gt_atTop (1 : ℝ)] with X h hx
  intro i hi he N q hq hN
  obtain ⟨hm,_,_,_⟩ := Replacement.Split.endpoints hx hi
  obtain ⟨hp,hr⟩ := h (a X i) (b X i) (fun t => Real.log X * N t) (center X) hm
    (geomEnd_succ _ _ _) (growth hx he)
    (fun t ht => scale_error hx (hN t (by simpa only [Finset.mem_insert,
      Finset.mem_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] using ht)))
  have hpos := Real.log_pos hx
  rw [center,center,← mul_sub] at hp
  rw [center,center,← mul_sub,← mul_sub,hq,mul_div_mul_left _ _ hpos.ne'] at hr
  exact rationalBase_error (pos_of_mul_pos_right hp hpos.le) hr

end Thin
end ECPoints.Conductor.HaarFinite.Tame
#print axioms ECPoints.Conductor.HaarFinite.Tame.Thin.relative
