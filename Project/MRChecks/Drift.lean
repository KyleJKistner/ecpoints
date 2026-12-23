import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds for the residual recursion

The inputs are the moments divided by the deterministic barrier
and a bound on products of coefficients over every interval.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Drift
open Finset

theorem scalar (a x : ℕ → ℝ) {C q K B : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (ha : ∀ i, 0 ≤ a i)
    (hprod : ∀ i ≤ n, (∏ j ∈ Ico i n, a j) ≤ C * q^(n-i))
    (hx : x 0 ≤ K) (step : ∀ i < n, x (i+1) ≤ a i * x i + B) :
    x n ≤ C * K + C * B * (1/(1-q)) := by
  let p := fun i => ∏ j ∈ Ico i n, a j
  have hp (i : ℕ) : 0 ≤ p i := prod_nonneg fun j _ => ha j
  have next (i : ℕ) (hi : i ∈ range n) :
      p (i+1) * x (i+1) - p i * x i ≤ C * B * q^(n-1-i) := by
    have h := mem_range.mp hi
    have e : p i = a i * p (i+1) := prod_eq_prod_Ico_succ_bot h a
    have hi' := mul_le_mul_of_nonneg_left (step i h) (hp (i+1))
    rw [mul_add,mul_left_comm _ (a i),← mul_assoc (a i),← e] at hi'
    apply le_trans (sub_le_iff_le_add'.mpr hi')
    have t := mul_le_mul_of_nonneg_right (hprod (i+1) h) hB
    rw [show n-(i+1)=n-1-i by omega, mul_right_comm] at t
    exact t
  have total := sum_le_sum next
  rw [sum_range_sub (fun i => p i * x i), ← mul_sum,
    sum_range_reflect (fun i => q^i) n] at total
  have pn : p n = 1 := by simp [p]
  rw [pn, one_mul] at total
  have start : p 0 * x 0 ≤ C * K := by
    refine (mul_le_mul_of_nonneg_left hx (hp 0)).trans ?_
    have h := hprod 0 (Nat.zero_le _)
    have l : C * q^(n-0) ≤ C := mul_le_of_le_one_right hC (pow_le_one₀ hq hq'.le)
    exact mul_le_mul_of_nonneg_right (h.trans l) hK
  have tail : (∑ i ∈ range n, q^i) ≤ 1/(1-q) := by
    rw [range_eq_Ico]
    simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq hq')
  have t := total.trans (mul_le_mul_of_nonneg_left tail (mul_nonneg hC hB))
  linarith

def envelope (C K q : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => 0
  | d+1 => C * K + C * (K * (1 + L * envelope C K q L d)) * (1/(1-q))

theorem nonneg {C q K : ℝ} (hC : 0 ≤ C) (hq' : q < 1) (hK : 0 ≤ K)
    (L d : ℕ) : 0 ≤ envelope C K q L d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [envelope]
    exact add_nonneg (mul_nonneg hC hK)
      (mul_nonneg (mul_nonneg hC (mul_nonneg hK (add_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg _) ih)))) (div_nonneg zero_le_one (sub_nonneg.mpr hq'.le)))

/-- Lower subspaces enter only through the finite bound on their number
and strict descent in dimension. The bound is independent of n. -/
theorem uniform {H : Type} (rank : H → ℕ) (lower : H → Finset H)
    (a x : H → ℕ → ℝ) {C q K : ℝ} {L n : ℕ}
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1) (hK : 0 ≤ K)
    (ha : ∀ U i, 0 ≤ a U i)
    (desc : ∀ U, ∀ V ∈ lower U, rank V < rank U)
    (card : ∀ U, (lower U).card ≤ L)
    (hprod : ∀ U j, j ≤ n → ∀ i ≤ j, (∏ t ∈ Ico i j, a U t) ≤ C * q^(j-i))
    (hx : ∀ U, x U 0 ≤ K)
    (step : ∀ U i, i < n → x U (i+1) ≤ a U i * x U i + K * (1 + ∑ V ∈ lower U, x V i))
    (d : ℕ) :
    ∀ U, rank U < d → ∀ j ≤ n, x U j ≤ envelope C K q L d := by
  induction d with
  | zero => intro U hu; omega
  | succ d ih =>
    intro U hu j hj
    have lb := nonneg hC hq' hK L d
    rw [envelope]
    refine scalar (a U) (x U) hC hq hq' hK
      (mul_nonneg hK (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) lb)))
      (ha U) (hprod U j hj) (hx U) ?_
    intro i hi
    have sub (V : H) (hv : V ∈ lower U) : x V i ≤ envelope C K q L d :=
      ih V (lt_of_lt_of_le (desc U V hv) (Nat.le_of_lt_succ hu)) i (hi.le.trans hj)
    have hs := sum_le_sum sub
    rw [sum_const,nsmul_eq_mul] at hs
    have h' := hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card U)) lb)
    exact (step U i (hi.trans_le hj)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h') hK))

end MRChecks.Drift
#print axioms MRChecks.Drift.uniform
