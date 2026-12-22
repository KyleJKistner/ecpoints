import Bridge.ProcyclicTiltFourierRamanujan
import Bridge.ProcyclicTiltFourierInversion

/-!
# Common arithmetic for the two integral Fourier counts
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
open Filter Finset
open scoped Topology Classical


variable (p : Nat.Primes) (n : ℕ)

def balance (f : ℕ → ℝ) : ℝ :=
  f 1 * ((p.val ^ (n+1) : ℕ) : ℝ) - f p.val * ((p.val ^ n : ℕ) : ℝ)

theorem sum_terms {A : Type*} (s : Finset A) (P : ℕ → A → Prop) :
    (∑ x ∈ s, terms p n (fun e => P e x)) =
      (balance p n (fun e => (s.filter (P e)).card) : ℂ) := by
  simp only [terms,balance,Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem balance_error (f g : ℕ → ℝ) (c : ℝ) {err : ℝ}
    (h : ∀ e, |f e - c * g e| ≤ err) :
    ‖(balance p n f : ℂ) - (c : ℂ) * (balance p n g : ℂ)‖ ≤
      (((p.val ^ (n+1) + p.val ^ n : ℕ) : ℝ)) * err := by
  rw [← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  unfold balance
  rw [show f 1 * ((p.val^(n+1) : ℕ) : ℝ) - f p.val * ((p.val^n : ℕ) : ℝ) -
    c * (g 1 * ((p.val^(n+1) : ℕ) : ℝ) - g p.val * ((p.val^n : ℕ) : ℝ)) =
    ((p.val^(n+1) : ℕ) : ℝ) * (f 1 - c * g 1) -
      ((p.val^n : ℕ) : ℝ) * (f p.val - c * g p.val) by ring,Nat.cast_add,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.sum_terms
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.balance_error
