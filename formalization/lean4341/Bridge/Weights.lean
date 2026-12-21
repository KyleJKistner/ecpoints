import Bridge.Mixing
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The parity-conditioned stationary weights

The product satisfies a₀=1 and aₙ₊₁/aₙ = q/(q^(n+1)−1).
The two parity masses
are equal and the q-power moment on either parity is q+1.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ECPoints.Mixing
open Filter Selmer.WidthTwo

def base (q : ℝ) (n : ℕ) : ℝ := q^n / ∏ i ∈ Finset.range n, (q^(i+1)-1)

def weight (q : ℝ) (e n : ℕ) := if n % 2 = e % 2 then base q n else 0
def total (q : ℝ) (e : ℕ) := ∑' n, weight q e n
def flux (q : ℝ) (e n : ℕ) := weight q e n / q^n

variable {q : ℝ} (hq : 2 ≤ q)

theorem base_succ (q : ℝ) (n : ℕ) :
    base q (n+1) = base q n * q / (q^(n+1)-1) := by
  unfold base
  rw [Finset.prod_range_succ,pow_succ q n]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

include hq

theorem power (n : ℕ) : 0 < q^(n+1)-1 :=
  sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < q) (by omega))

theorem positive (n : ℕ) : 0 < base q n := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [base_succ]
    exact div_pos (mul_pos ih (by linarith)) (power hq n)

theorem base_sum : Summable (base q) := by
  refine summable_of_ratio_norm_eventually_le (by norm_num : (1:ℝ)/2 < 1)
    (eventually_atTop.mpr ⟨2,fun n hn => ?_⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (positive hq (n+1)),
    abs_of_pos (positive hq n),base_succ,div_le_iff₀ (power hq n)]
  have h₀ : 0 ≤ q := by linarith
  have h₁ : 4 ≤ q^n :=
    le_trans (by nlinarith : 4 ≤ q^2) (pow_le_pow_right₀ (by linarith) hn)
  have h₂ : 2*q ≤ q^(n+1)-1 := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right h₁ h₀]
  linarith only [mul_le_mul_of_nonneg_left h₂ (positive hq n).le]

theorem weight_nonneg (e n : ℕ) : 0 ≤ weight q e n := by
  unfold weight
  split
  · exact (positive hq _).le
  · exact le_rfl

theorem weight_sum (e : ℕ) : Summable (weight q e) := by
  apply Summable.of_nonneg_of_le (weight_nonneg hq e) _ (base_sum hq)
  intro n
  unfold weight
  split
  · exact le_rfl
  · exact (positive hq _).le

theorem total_pos (e : ℕ) : 0 < total q e :=
  (weight_sum hq e).tsum_pos (weight_nonneg hq e) e (by simpa [weight] using positive hq e)

theorem recursion (e n : ℕ) :
    weight q e (n+1) * (q^(n+1)-1) = weight q (e+1) n * q := by
  have he : (n+1)%2 = e%2 ↔ n%2 = (e+1)%2 := by omega
  unfold weight
  simp only [he]
  split
  · rw [base_succ,div_mul_cancel₀ _ (power hq n).ne']
  · simp

theorem balance (e n : ℕ) :
    weight q e (n+1) - flux q e (n+1) = flux q (e+1) n := by
  have hp : 0 < q := by linarith
  unfold flux
  have hr := recursion hq e n
  rw [pow_succ] at hr ⊢
  field_simp
  linarith

theorem flux_bounds (e n : ℕ) : 0 ≤ flux q e n ∧ flux q e n ≤ weight q e n :=
  ⟨div_nonneg (weight_nonneg hq e n) (pow_nonneg (by linarith) n),
    div_le_self (weight_nonneg hq e n) (one_le_pow₀ (by linarith))⟩

theorem flux_sum (e : ℕ) : Summable (flux q e) :=
  Summable.of_nonneg_of_le (fun n => (flux_bounds hq e n).1)
    (fun n => (flux_bounds hq e n).2) (weight_sum hq e)

omit hq in
theorem periodic (q : ℝ) (e : ℕ) : weight q (e+2) = weight q e := by
  funext n
  simp [weight]

omit hq in
theorem flux_periodic (q : ℝ) (e : ℕ) : flux q (e+2) = flux q e := by
  funext n
  rw [flux,flux,periodic]

theorem split_total (e : ℕ) : total q e = (∑' n, flux q e n) + ∑' n, flux q (e+1) n := by
  have hs := ((weight_sum hq e).sub (flux_sum hq e)).tsum_eq_zero_add
  rw [(weight_sum hq e).tsum_sub (flux_sum hq e)] at hs
  simp_rw [balance hq] at hs
  have hz : weight q e 0 - flux q e 0 = 0 := by simp [flux]
  rw [hz,zero_add] at hs
  exact eq_add_of_sub_eq' hs

theorem equal_total (e : ℕ) : total q (e+1) = total q e := by
  rw [split_total hq (e+1), split_total hq e,show e+1+1=e+2 by rfl,flux_periodic,add_comm]

theorem moment_sum (e : ℕ) : Summable (fun n => weight q e n * q^n) := by
  rw [← summable_nat_add_iff 1]
  have hi := ((summable_nat_add_iff 1).mpr (weight_sum hq e)).add
    ((weight_sum hq (e+1)).mul_right q)
  refine hi.congr fun n => ?_
  linarith only [recursion hq e n]

theorem moment (e : ℕ) :
    (∑' n, weight q e n * q^n) = total q e * (q+1) := by
  have he (n : ℕ) :
      weight q e (n+1) * q^(n+1) = weight q e (n+1) + weight q (e+1) n * q := by
    linarith only [recursion hq e n]
  have h := (weight_sum hq e).tsum_eq_zero_add
  have ht := equal_total hq e
  unfold total at *
  rw [(moment_sum hq e).tsum_eq_zero_add]
  simp_rw [he]
  rw [((summable_nat_add_iff 1).mpr (weight_sum hq e)).tsum_add
    ((weight_sum hq (e+1)).mul_right q),tsum_mul_right,pow_zero,mul_one,ht]
  linarith only [h]

end ECPoints.Mixing
#print axioms ECPoints.Mixing.equal_total
#print axioms ECPoints.Mixing.moment
