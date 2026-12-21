import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nonvanishing at every even-conductor place, including residue size two

Suppose unramified fields of degree f carry sign w^f. Replace z by wz.
After the usual local mass exponential formula the signed generating series
is [∏_{e ≥ 2}(1 - t^(e-1) z^e)/(1-z)] exp(B), where t=1/q. The
coefficient B_j is the sum of the signed and the unsigned weights of
ramified degree-j fields, hence is nonnegative. This file proves a
lower bound for every coefficient of that factorization.

All operations are finite. No convergence argument is required.
-/
namespace ECPoints.EvenMass
noncomputable section
open Finset

/-- Degree n of (1-z)⁻¹ times the first m numerator factors. -/
def initial (t : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m+1, n => initial t m n -
      if m+2 ≤ n then t^(m+1) * initial t m (n-(m+2)) else 0

theorem initial_bounds {t : ℝ} (ht : 0 < t) (hq : t ≤ 1/2) (m n : ℕ) :
    t^m ≤ initial t m n ∧ initial t m n ≤ 1 := by
  induction m generalizing n with
  | zero => simp [initial]
  | succ m ih =>
    have hm := ih n
    have tp : 0 < t^m := pow_pos ht _
    have step : 2 * t^(m+1) ≤ t^m := by
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hq tp.le]
    have hp : 0 < t^(m+1) := pow_pos ht _
    rw [initial]
    split
    · have hn := ih (n-(m+2))
      have lo := mul_nonneg hp.le (tp.le.trans hn.1)
      have hi := mul_le_mul_of_nonneg_left hn.2 hp.le
      constructor <;> linarith
    · constructor <;> linarith

def convolution (a b : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), a (n-i) * b i

theorem convolution_nonneg {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (n : ℕ) : 0 ≤ convolution a b n :=
  sum_nonneg (fun i _ => mul_nonneg (ha (n-i)) (hb i))

theorem convolution_base {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (h₀ : 1 ≤ b 0) (n : ℕ) : a n ≤ convolution a b n := by
  have h := single_le_sum (f := fun i => a (n-i) * b i)
    (fun i _ => mul_nonneg (ha _) (hb _))
    (show 0 ∈ range (n+1) by simp)
  exact le_trans (by simpa using mul_le_mul_of_nonneg_left h₀ (ha n)) h

def powCoeff (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => convolution b (powCoeff b k) n

/-- Degree n of exp(B), with B₀=0 in the application. -/
def expCoeff (b : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), powCoeff b k n / (k.factorial : ℝ)

theorem powCoeff_nonneg {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (k n : ℕ) :
    0 ≤ powCoeff b k n := by
  induction k generalizing n with
  | zero => rw [powCoeff]; split <;> simp
  | succ k ih => exact convolution_nonneg hb ih n

theorem expCoeff_nonneg {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    0 ≤ expCoeff b n :=
  sum_nonneg (fun k _ => div_nonneg (powCoeff_nonneg hb k n) (by positivity))

theorem expCoeff_zero (b : ℕ → ℝ) : expCoeff b 0 = 1 := by
  simp [expCoeff,powCoeff]

/-- No choice of signs on ramified fields can drive the degree-n coefficient
below t^(n-1). In particular the inequality is strict against zero at t=1/2. -/
theorem signed_mass_lower {t : ℝ} (ht : 0 < t) (hq : t ≤ 1/2)
    {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    t^(n-1) ≤ convolution (initial t (n-1)) (expCoeff b) n := by
  refine (initial_bounds ht hq (n-1) n).1.trans ?_
  exact convolution_base (fun i => (pow_pos ht _).le.trans (initial_bounds ht hq _ i).1)
    (expCoeff_nonneg hb) (expCoeff_zero b).ge n

theorem even_nonzero {t : ℝ} (ht : 0 < t) (hq : t ≤ 1/2)
    {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (n : ℕ)
    {D u μ : ℝ} (hD : D ≠ 0) (hu : u ≠ 0)
    (hμ : μ = u * convolution (initial t (n-1)) (expCoeff b) n / D) : μ ≠ 0 := by
  rw [hμ]
  exact div_ne_zero (mul_ne_zero hu (ne_of_gt
    ((pow_pos ht _).trans_le (signed_mass_lower ht hq hb n)))) hD

end
end ECPoints.EvenMass
