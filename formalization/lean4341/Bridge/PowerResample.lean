import Selmer.Exposure
import Selmer.Support
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Resampling one vector of Frobenius values

Weights are measured on the original sample. We compare each fibre
with the uniform redistribution of its own weight. The comparison
works with a mean-square error budget and permits an empty fibre.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Resample
open Selmer.Support Selmer.Exposure
open scoped Classical

variable {L : Type*} [Fintype L] (w : L → ℚ)

theorem preserve : (∑ _ : L, uniform w) = ∑ i, w i := by
  cases isEmpty_or_nonempty L
  · simp
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uniform, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem centered : ∑ i, (w i - uniform w) = 0 := by
  rw [Finset.sum_sub_distrib, preserve, sub_self]

theorem minimizes (c : ℚ) : ∑ i, (w i - uniform w)^2 ≤ ∑ i, (w i - c)^2 := by
  have step (i : L) : (w i - uniform w)^2 +
      (2 * (uniform w - c)) * (w i - uniform w) ≤ (w i - c)^2 := by
    nlinarith only [sq_nonneg (uniform w - c)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rwa [Finset.sum_add_distrib, ← Finset.mul_sum, centered, mul_zero, add_zero] at h

theorem cut_square (P : L → Prop) (c : ℚ) :
    (2 * (mass w P - mass (fun _ => uniform w) P))^2 ≤
      (Fintype.card L : ℚ) * ∑ i, (w i - c)^2 := by
  let s (i : L) : ℚ := if P i then 1 else -1
  have one (i : L) : s i ^ 2 = 1 := by unfold s; split <;> norm_num
  have e (i : L) : s i * (w i - uniform w) =
      2 * ((if P i then w i else 0) - (if P i then uniform w else 0)) -
      (w i - uniform w) := by
    by_cases h : P i <;> simp [s,h]
    ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s (fun i => w i - uniform w)
  simp_rw [e,one] at cs
  rw [Finset.sum_sub_distrib, centered, sub_zero, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left (minimizes w c) (by positivity))

theorem cut_rms {c δ : ℚ} (pos : 0 ≤ δ)
    (rms : ∑ i, (w i - c)^2 ≤ (Fintype.card L : ℚ) * δ^2) (P : L → Prop) :
    |mass w P - mass (fun _ => uniform w) P| ≤ Fintype.card L * δ / 2 := by
  have h := (cut_square w P c).trans (mul_le_mul_of_nonneg_left rms (by positivity))
  apply abs_le.mpr
  constructor <;> nlinarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℚ) (Fintype.card L)) pos]

theorem rms_of_atoms {c δ : ℚ} (atoms : ∀ i, |w i - c| ≤ δ) :
    ∑ i, (w i - c)^2 ≤ (Fintype.card L : ℚ) * δ^2 := by
  have h (i) : (w i - c)^2 ≤ δ^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (atoms i) 2
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem cut {c δ : ℚ} (pos : 0 ≤ δ) (atoms : ∀ i, |w i - c| ≤ δ)
    (P : L → Prop) :
    |mass w P - mass (fun _ => uniform w) P| ≤ Fintype.card L * δ / 2 := by
  exact cut_rms w pos (rms_of_atoms w atoms) P

end ECPoints.Resample

#print axioms ECPoints.Resample.cut_square
#print axioms ECPoints.Resample.cut_rms
#print axioms ECPoints.Resample.cut
