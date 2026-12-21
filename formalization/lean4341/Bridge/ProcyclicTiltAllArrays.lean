import Bridge.ProcyclicTiltAllRows
import Bridge.PowerReplacementMargin

/-!
# Applying the one marked width-two certificate to every eligible array
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal.Replacement
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {d m : ℕ} {a t u v s f : ℝ}

theorem WidePaid.all (h : WidePaid a t u v s f) (ha : 0 < a) (ht : 0 < t)
    (P : ArrayData E p d m) (I : Finset Nat.Primes)
    (fixed : (P.base.fixedRank I : ℝ) ≤ f)
    (other : ((∑ q ∈ I, P.base.chance q : ℚ) : ℝ) ≤ v - s + u + f)
    (keep : s-f ≤ ((∑ i, P.rho i : ℚ) : ℝ)) :
    (P.multiplier I : ℝ) < Real.exp (-(a/4*t)) ∧ P.multiplier I ≤ 1 := by
  have le : (P.base.load I : ℝ) ≤
      (P.base.fixedRank I : ℝ) + 3 * ((∑ q ∈ I, P.base.chance q : ℚ) : ℝ) := by
    exact_mod_cast P.base.load_le I
  have e : (P.base.load I : ℝ) + a/4*t < (P.credit : ℝ) := by
    rw [ArrayData.credit,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_ofNat]
    unfold WidePaid at h
    linarith only [le,h,fixed,other,keep]
  constructor
  · apply lt_of_le_of_lt (P.multiplier_le I)
    rw [Real.exp_lt_exp,Rat.cast_sub]
    linarith only [e]
  · apply P.sufficient I
    have h' : (P.base.load I : ℝ) ≤ (P.credit : ℝ) := by
      linarith only [e,mul_pos ha ht]
    exact_mod_cast h'

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.WidePaid.all
