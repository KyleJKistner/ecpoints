import Bridge.PowerReplacementResult
import Mathlib.Analysis.Complex.Exponential

/-!
# A sufficient rational inequality on pre-label data

The condition refers to the projected inertia probabilities and to
fixed outside hits alone. It does not refer to the outcomes of any
of the independently drawn labels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}

private theorem exp_prod {ι : Type} (s : Finset ι) (x : ι → ℚ)
    (nn : ∀ i ∈ s, 0 ≤ 1 + x i) :
    ((∏ i ∈ s, (1 + x i) : ℚ) : ℝ) ≤ Real.exp ((∑ i ∈ s, x i : ℚ) : ℝ) := by
  push_cast
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i h => ?_) fun i _ => ?_
  · exact_mod_cast nn i h
  · rw [add_comm]
    exact Real.add_one_le_exp _

private theorem exp_two (n : ℕ) : (2 : ℝ)^n ≤ Real.exp n := by
  have e : (2:ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by positivity) e n

namespace Assignment
variable (B : Assignment E p d) (I : Finset Nat.Primes)

def fixedRank := c₃ E p + ∑ v ∈ B.kept \ I, if B.hit v then width E p v else 0

theorem fixedPart_eq : B.fixedPart I = 2^B.fixedRank I := by
  rw [fixedPart,fixedRank,pow_add,← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by by_cases h : B.hit v <;> simp [factor,h]

theorem fixedRank_all (full : B.kept ⊆ I) : B.fixedRank I = c₃ E p := by
  simp [fixedRank,Finset.sdiff_eq_empty_iff_subset.mpr full]

def extra (v : Nat.Primes) := ((2:ℚ)^width E p v - 1) * B.chance v

theorem chance_nonneg (v : Nat.Primes) : 0 ≤ B.chance v := by
  unfold chance
  split <;> positivity

theorem extra_nonneg (v : Nat.Primes) : 0 ≤ B.extra v :=
  mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (B.chance_nonneg v)

theorem extra_le (v : Nat.Primes) : B.extra v ≤ 3 * B.chance v := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (width_le_two E p v)
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (B.chance_nonneg v)

def load : ℚ := B.fixedRank I + ∑ v ∈ I, B.extra v

theorem load_le : B.load I ≤ B.fixedRank I + 3 * ∑ v ∈ I, B.chance v := by
  rw [load,Finset.mul_sum]
  exact add_le_add_right (Finset.sum_le_sum fun v _ => B.extra_le v) _

theorem prediction_nonneg : 0 ≤ B.prediction I :=
  mul_nonneg (B.fixedPart_nonneg I) (Finset.prod_nonneg fun v _ =>
    add_nonneg zero_le_one (B.extra_nonneg v))

theorem prediction_le : (B.prediction I : ℝ) ≤ Real.exp (B.load I : ℝ) := by
  have h := exp_prod I B.extra (fun v _ => add_nonneg zero_le_one (B.extra_nonneg v))
  rw [prediction,B.fixedPart_eq,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
    load,Rat.cast_add,Rat.cast_natCast,Real.exp_add]
  exact mul_le_mul (exp_two _) h
    (Rat.cast_nonneg.mpr (Finset.prod_nonneg fun v _ =>
      add_nonneg zero_le_one (B.extra_nonneg v))) (Real.exp_pos _).le

end Assignment

namespace ArrayData
variable (A : ArrayData E p d m) (I : Finset Nat.Primes)

theorem rho_le (i : Fin m) : A.rho i ≤ 1 := by
  have hp : (1:ℚ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  rw [rho,div_le_iff₀ (by positivity),one_mul]
  exact pow_le_pow_right₀ hp (Nat.succ_le_succ (A.panel i).le)

def credit : ℚ := 2 * (∑ i, A.rho i) / 3

theorem reduction_le : (A.reduction : ℝ) ≤ Real.exp ((-A.credit : ℚ) : ℝ) := by
  have e : -A.credit = ∑ i, -(2 * A.rho i / 3) := by
    rw [credit,Finset.mul_sum,Finset.sum_div,Finset.sum_neg_distrib]
  rw [e,reduction]
  simp only [sub_eq_add_neg]
  exact exp_prod _ _ fun i _ => by linarith only [A.rho_le i]

theorem multiplier_le : (A.multiplier I : ℝ) ≤ Real.exp ((A.base.load I - A.credit : ℚ) : ℝ) := by
  rw [multiplier,Rat.cast_mul,sub_eq_neg_add,Rat.cast_add,Real.exp_add]
  exact mul_le_mul A.reduction_le (A.base.prediction_le I)
    (Rat.cast_nonneg.mpr (A.base.prediction_nonneg I)) (Real.exp_pos _).le

theorem sufficient (e : A.base.load I ≤ A.credit) : A.multiplier I ≤ 1 := by
  have h : (A.multiplier I : ℝ) ≤ 1 :=
    (A.multiplier_le I).trans (Real.exp_le_one_iff.mpr (Rat.cast_nonpos.mpr (sub_nonpos.mpr e)))
  exact_mod_cast h

theorem sufficient_width (e : A.base.fixedRank I + 3 * (∑ v ∈ I, A.base.chance v) ≤ A.credit) :
    A.multiplier I ≤ 1 := A.sufficient I ((A.base.load_le I).trans e)

theorem sufficient_window {u δ : ℚ} (fixed : (A.base.fixedRank I : ℚ) ≤ δ)
    (inside : 19*u/20 - δ ≤ ∑ i, A.rho i)
    (outside : (∑ v ∈ I, A.base.chance v) ≤ u/20 + δ)
    (small : 280*δ ≤ 29*u) : A.multiplier I ≤ 1 := by
  apply A.sufficient_width I
  unfold credit
  linarith only [fixed,inside,outside,small]

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.multiplier_le
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.sufficient
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.sufficient_window
