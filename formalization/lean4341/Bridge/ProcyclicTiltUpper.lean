import Bridge.ProcyclicTiltTail
import Mathlib.Algebra.BigOperators.Field
import Bridge.PowerResampleBounded

/-!
# A bounded conditional estimate before replacement

Only the initial-height upper bound and the nominal schedule enter
the averaged inequality. The actual rank can depend on the old mark.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift ECPoints.Resample Selmer.Drift

variable {L : Type} [Fintype L]

/-- An upper bound valid outside discarded histories. The sum condition
is an average of costs under the new law. -/
structure Budget (t : List ℚ) (m : L → ℚ) : Prop where
  valid : Valid t
  nonneg : ∀ z, 0 ≤ m z
  pay : decay (t.map lower) * ∑ z, m z ≤ Fintype.card L

variable {t : List ℚ} {m : L → ℚ}

theorem Budget.sum (pay : Budget t m) (n : ℕ) :
    (∑ z, cap t n (m z)) ≤ (Fintype.card L : ℚ) * (8 / base^n) := by
  have le := sum_le_sum (s := (univ : Finset L)) (fun z _ =>
    min_le_right (1:ℚ) ((7 + decay (t.map lower)*m z) / base^n))
  apply le.trans
  rw [← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (pow_nonneg positive.le _)
  linarith only [pay.pay]

theorem Budget.mean [Nonempty L] (pay : Budget t m) {b : ℚ} (hb : 0 ≤ b) (n : ℕ) :
    (∑ z : L, even L b z * cap t n (m z)) ≤ b * (8 / base^n) := by
  unfold even
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (pay.sum n) (div_nonneg hb (Nat.cast_nonneg _))).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem rate_bounds {Ω : Type*} (S : Finset Ω) (P : Ω → Prop) :
    0 ≤ rate S P ∧ rate S P ≤ 1 :=
  ⟨div_nonneg (mass_nonneg _) (mass_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (mass_nonneg _)⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Budget.sum
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Budget.mean
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.rate_bounds
