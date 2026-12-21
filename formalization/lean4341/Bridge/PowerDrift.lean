import Selmer.Drift
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Drift for varying projected inertia orders

This extends the archive's constant-activity tail bound to the rational
activity schedules used in the abelian proof. An initial height up to
43 percent of the sum of the nominal activation probabilities suffices.
The number of stages and the schedule can vary with the initial history.
-/

set_option autoImplicit false
namespace ECPoints.Drift
open Selmer.Drift

theorem factor_le_exp {t : List ℚ} (ht : Valid t) :
    (factor t : ℝ) ≤ Real.exp (-(5/16) * (t.sum : ℝ)) := by
  induction t with
  | nil => simp [factor]
  | cons a t ih =>
    have hv : Valid t := fun x h => ht x (List.mem_cons_of_mem a h)
    have h0 : 0 ≤ (factor t : ℝ) := by exact_mod_cast (bounds hv).1
    have ha := Real.add_one_le_exp (-(5/16) * (a : ℝ))
    rw [factor,List.sum_cons]
    push_cast only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_one]
    rw [mul_add, Real.exp_add]
    exact mul_le_mul (by linarith only [ha]) (ih hv) h0 (Real.exp_pos _).le

theorem attenuation {t : List ℚ} (ht : Valid t) {h : ℕ}
    (hs : (h : ℝ) * Real.log 2 ≤ 5/16 * (t.sum : ℝ)) : factor t * 2^h ≤ 1 := by
  have b : (factor t : ℝ) * 2^h ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (factor_le_exp ht)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) h)).trans ?_
    have e : (2:ℝ)^h = Real.exp ((h:ℝ)*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    rw [e, ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  exact_mod_cast b

theorem tail_budget {n h : ℕ} {t : List ℚ} {q : ℚ}
    (tree : Tail n t h q) (ht : Valid t)
    (hs : (h : ℝ) * Real.log 2 ≤ 5/16 * (t.sum : ℝ)) :
    q * 2^n ≤ 69 / 5 := by
  have h₀ := (bounds ht).1
  have h₁ := tail_bound tree ht
  unfold risk at h₁
  linarith only [h₁, h₀, attenuation ht hs]

theorem varying_tail {n h : ℕ} {t : List ℚ} {q : ℚ}
    (tree : Tail n t h q) (ht : Valid t)
    (hs : 96 * (h : ℚ) ≤ 43 * t.sum) :
    q * 2^n ≤ 69 / 5 := by
  have h' : 96 * (h : ℝ) ≤ 43 * (t.sum : ℝ) := by exact_mod_cast hs
  refine tail_budget tree ht ?_
  have h₀ := Nat.cast_nonneg (α := ℝ) h
  linarith only [h', h₀, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h₀]

end ECPoints.Drift

#print axioms ECPoints.Drift.tail_budget
#print axioms ECPoints.Drift.varying_tail
