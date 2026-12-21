import Bridge.ProcyclicTiltRow
import Bridge.PowerReplacementMargin

/-!
# Actual local labels, including bad and inactive sites

The upper bound uses the active projected inertia order as the
cardinality of the local test. No independent distribution for the
old assignment is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.Global.NorthBridge
open Selmer.Drift MarkedData
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d : ℕ}
    (B : Assignment E p d) (I : Finset Nat.Primes) (odd : 3 ≤ p.val)

include odd in
theorem test_size (v : Nat.Primes) :
    (Fintype.card {y // B.testLabel v y} : ℚ) =
      Fintype.card (Sampling.Cyclic p (d+1)) * B.chance v := by
  by_cases hv : v ∈ MarkedData.active E p B.seed
  · rw [B.local_count odd v hv,Assignment.chance,ite_eq_left hv,
      ← Nat.card_eq_fintype_card (α := Sampling.Cyclic p (d+1)),Sampling.cyclic_card,
      Nat.cast_pow,mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero))]
  · simp [Assignment.testLabel,Assignment.chance,hv]

def assignment (odd : 3 ≤ p.val) (t : List ℚ) (ht : Valid t) :
    Row (Assignment.Inputs p d I) where
  I := I
  M := Sampling.Cyclic p (d+1)
  label := Equiv.refl _
  width v := MarkedData.width E p v.val
  le v := width_le_two E p v.val
  hit v := B.testLabel v.val
  θ v := B.chance v.val
  nonneg v := B.chance_nonneg v.val
  freq v := test_size B odd v.val
  fixed := B.fixedRank I
  t := t
  valid := ht


theorem assignment_rank (hi : (residual E p).IsIrreducible) (t : List ℚ) (ht : Valid t)
    (z : Assignment.Inputs p d I) :
    base^(B.vary I z).rank ≤ (assignment B I odd t ht).cost z := by
  apply pow_le_pow_right₀ one_le
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp
  refine (B.rank_cost I z odd hi).trans_eq ?_
  change B.fixedPart I * ∏ v : ↥I, B.cost v.val (z v) =
    (2:ℚ) ^ (B.fixedRank I +
      ∑ v : ↥I, if B.testLabel v.val (z v) then MarkedData.width E p v.val else 0)
  rw [B.fixedPart_eq I,pow_add,← prod_pow_eq_pow_sum]
  exact congrArg (_ * ·) (prod_congr rfl fun v _ => by
    by_cases h : B.testLabel v.val (z v) <;> simp [Assignment.cost,h])

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.test_size
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.assignment
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.assignment_rank
