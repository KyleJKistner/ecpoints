import MRField.Euler
import Mathlib.Tactic.Ring

/-!
# Double counting a chosen factor

Marking a prime factor by its logarithm allows Chebyshev bounds
to be used directly, without a Tauberian theorem for the family.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Euler
open Finset Real
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {X : ℝ}


theorem atom_nonneg (hq : ∀ v, 1 ≤ q v) {v : V} (hw : 0 ≤ w v) :
    0 ≤ w v * log (q v) := mul_nonneg hw (Real.log_nonneg (hq v))

theorem theta_mono (hq : ∀ v, 1 ≤ q v) (hw : ∀ v ∈ D, 0 ≤ w v) {E : Finset V}
    (h : E ⊆ D) (X : ℝ) : theta q w E X ≤ theta q w D X := by
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) fun v hv _ =>
    atom_nonneg hq (hw v (mem_below.mp hv).1)

theorem theta_nonneg (hq : ∀ v, 1 ≤ q v) (hw : ∀ v ∈ D, 0 ≤ w v) (X : ℝ) :
    0 ≤ theta q w D X :=
  sum_nonneg fun _ hv => atom_nonneg hq (hw _ (mem_below.mp hv).1)

theorem log_val (hq : ∀ v, 1 ≤ q v) (s : Finset V) :
    log (val q s) = ∑ v ∈ s, log (q v) :=
  Real.log_prod fun v _ => (zero_lt_one.trans_le (hq v)).ne'

theorem double (hq : ∀ v, 1 ≤ q v) (w : V → ℝ) (D : Finset V) (X : ℝ) :
    score q w D X =
      ∑ t ∈ D.powerset, val w t * theta q w (D \ t) (X / val q t) := by
  unfold score window
  rw [sum_filter]
  have e (P : Prop) [Decidable P] (x y : ℝ) :
      (if P then x*y else 0) = (if P then x else 0)*y := by split <;> simp
  simp_rw [e, log_val hq, mul_sum]
  rw [pick]
  apply sum_congr rfl
  intro t _
  rw [theta,below,sum_filter,mul_sum]
  apply sum_congr rfl
  intro v hv
  have h := (mem_sdiff.mp hv).2
  simp only [val_insert h,le_div_iff₀ (val_pos hq t)]
  split <;> ring

def logDerivative (q w : V → ℝ) (D : Finset V) :=
  ∑ v ∈ D, w v * log (q v) / q v

theorem derivative_bound (hq : ∀ v, 1 ≤ q v) (hw : ∀ v ∈ D, 0 ≤ w v) :
    ∑ t ∈ D.powerset, val w t / val q t * log (val q t) ≤
      harmonic q w D * logDerivative q w D := by
  simp_rw [log_val hq,mul_sum]
  rw [pick,expand,logDerivative,sum_mul]
  apply sum_le_sum
  intro t ht
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show D \ t ⊆ D from sdiff_subset)
    (fun v hv _ => mul_nonneg (div_nonneg
      (val_nonneg (fun i hi => hw i (mem_powerset.mp ht hi))) (val_pos hq _).le)
        (div_nonneg (atom_nonneg hq (hw v hv)) (zero_le_one.trans (hq v)))))
  apply le_of_eq
  apply sum_congr rfl
  intro v hv
  rw [val_insert (mem_sdiff.mp hv).2,val_insert (mem_sdiff.mp hv).2]
  ring

end MRField.Euler
