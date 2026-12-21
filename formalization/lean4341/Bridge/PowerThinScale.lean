import Bridge.PowerThinMarked
import Bridge.ConductorConditionalSampling

/-!
# Scaling the ordinary prime count on retained intervals

Use log X as the common scale in the normalized marked count.
A fixed logarithmic factor in the error is absorbed before use.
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

open ECPoints.Curve.Sampling

def center (X t : ℝ) := Real.log X * primeMass t
def allowance (c X t : ℝ) := endpointLoss c X t / Real.log X

variable {X c K t : ℝ} {i : ℕ}

theorem growth (hx : 1 < X) (h : enough X i) :
    (b X i - a X i) / Real.log X ≤ center X (b X i) - center X (a X i) := by
  rw [center,center, ← mul_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.log_pos hx).le)
  have hpos := Real.log_pos hx
  exact le_of_eq (by field_simp)

theorem scale_error (hx : 1 < X) {A B : ℝ}
    (h : |A - B| ≤ K * allowance c X t) :
    |Real.log X * A - Real.log X * B| ≤ K * endpointLoss c X t := by
  have hpos := Real.log_pos hx
  rw [← mul_sub, abs_mul, abs_of_pos hpos]
  refine (mul_le_mul_of_nonneg_left h hpos.le).trans ?_
  unfold allowance
  exact le_of_eq (by field_simp)

theorem scale_complex (hx : 1 < X) {A B : ℂ}
    (h : ‖A - B‖ ≤ K * allowance c X t) :
    ‖(Real.log X : ℂ) * A - (Real.log X : ℂ) * B‖ ≤ K * endpointLoss c X t := by
  have hpos := Real.log_pos hx
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
  refine (mul_le_mul_of_nonneg_left h hpos.le).trans ?_
  unfold allowance
  exact le_of_eq (by field_simp)

end Thin
end ECPoints.Conductor.HaarFinite.Tame
#print axioms ECPoints.Conductor.HaarFinite.Tame.Thin.growth
#print axioms ECPoints.Conductor.HaarFinite.Tame.Thin.scale_complex
