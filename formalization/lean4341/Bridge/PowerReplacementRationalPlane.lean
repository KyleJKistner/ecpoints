import Bridge.ProcyclicSamplingWidths
import Bridge.PowerReplacementRational
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
# The non-silent determinant-one elements are exactly p-torsion

This also includes the identity and does not require p to be odd.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open Matrix ECPoints.Curve.Sampling.Gamma
variable (p : Nat.Primes) (A : PlaneSL p)

theorem trace_nilpotent (h : tr p A = 2) : (A.val - 1)^2 = 0 := by
  have e := A.property
  rw [det_fin_two] at e
  unfold tr at h
  rw [pow_two]
  ext i j
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.sub_apply,Matrix.one_apply,
      Matrix.zero_apply,Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,↓reduceIte,sub_zero]
  · linear_combination A.val 0 0 * h - e
  · linear_combination A.val 0 1 * h
  · linear_combination A.val 1 0 * h
  · linear_combination A.val 1 1 * h - e

theorem p_power_iff : A ^ p.val = 1 ↔ tr p A = 2 := by
  have he : A ^ p.val = 1 ↔ (A.val - 1) ^ p.val = 0 := by
    rw [sub_pow_char_of_commute p.val (Commute.one_right _),one_pow,sub_eq_zero,
      ← Matrix.SpecialLinearGroup.coe_pow]
    exact Subtype.ext_iff
  rw [he]
  constructor
  · intro h
    have hd := congrArg Matrix.det h
    rw [det_pow,det_zero] at hd
    exact (det_iff p A).mp (eq_zero_of_pow_eq_zero hd)
  · exact fun h => pow_eq_zero_of_le p.property.two_le (trace_nilpotent p A h)

theorem width_zero_iff : dim p A = 0 ↔ A ^ p.val ≠ 1 := by
  exact (dim_eq_zero p A).trans (not_congr (p_power_iff p A).symm)

theorem width_one_iff : dim p A = 1 ↔ A ^ p.val = 1 ∧ A ≠ 1 := by
  rw [dim_eq_one,p_power_iff]

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.trace_nilpotent
#print axioms ECPoints.Exclusion.PrimeIdeals.p_power_iff
#print axioms ECPoints.Exclusion.PrimeIdeals.width_zero_iff
#print axioms ECPoints.Exclusion.PrimeIdeals.width_one_iff
