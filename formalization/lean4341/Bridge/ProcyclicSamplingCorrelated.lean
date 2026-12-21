import Bridge.ProcyclicSamplingVariance

/-!
# Robust concentration without exact pairwise independence

Errors are absolute errors of the possibly unnormalised law. Each
diagonal uses one single-indicator error, each ordered off-diagonal
pair one upper error for the joint event and two single errors.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments
open Selmer.Trials Finset
open scoped Classical

variable {Ω ι : Type*} [Fintype Ω] (μ : Law Ω)

variable (I : Finset ι) (H : ι → Ω → Prop) (r : ι → ℚ)
    {ε δ : ℚ} (hε : 0 ≤ ε)
    (hr : ∀ i ∈ I, 0 ≤ r i ∧ r i ≤ 1)
    (h₁ : ∀ i ∈ I, |μ.mass (H i) - r i * total μ| ≤ ε)
    (h₂ : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      μ.mass (fun g => H i g ∧ H j g) - r i * r j * total μ ≤ δ)

include hr h₁

theorem diagonal_le (i : ι) (hi : i ∈ I) :
    cov μ H r i i ≤ total μ / 4 + ε := by
  obtain ⟨a,b⟩ := hr i hi
  have ht : |1 - 2*r i| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h := mul_le_mul ht (h₁ i hi) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at h
  have hs := le_trans (le_abs_self _) h
  have hx : r i * (1-r i) ≤ 1/4 := by nlinarith [sq_nonneg (r i - 1/2)]
  have hy := mul_le_mul_of_nonneg_right hx (total_nonneg μ)
  simp only [cov,and_self]
  linarith only [hs,hy]

include hε h₂

theorem outside_le (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) (ne : i ≠ j) :
    cov μ H r i j ≤ δ + 2*ε := by
  obtain ⟨a,b⟩ := hr i hi
  obtain ⟨c,d⟩ := hr j hj
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp (h₁ i hi)).1 c
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp (h₁ j hj)).1 a
  have h₅ := mul_le_mul_of_nonneg_right b hε
  have h₆ := mul_le_mul_of_nonneg_right d hε
  rw [cov]
  linarith only [h₂ i hi j hj ne,h₃,h₄,h₅,h₆]

theorem correlated_second :
    sumLaw μ (fun g => ((successes I H g : ℚ) - ∑ i ∈ I, r i)^2) ≤
      I.card * (total μ / 4 + ε + ((I.card - 1 : ℕ) : ℚ) * (δ + 2*ε)) := by
  have he : sumLaw μ (fun g => ((successes I H g : ℚ) - ∑ i ∈ I, r i)^2) =
      ∑ i ∈ I, ∑ j ∈ I, cov μ H r i j := by
    simpa only [score_one,center,one_mul] using second μ I H (fun _ => 1) r
  rw [he,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [← add_sum_erase _ _ hi]
  apply add_le_add (diagonal_le μ I H r hr h₁ i hi)
  have h : (I.erase i).card = I.card - 1 := card_erase_of_mem hi
  rw [← h,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj =>
    outside_le μ I H r hε hr h₁ h₂ i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm

theorem correlated_tail (t : ℚ) (ht : 0 ≤ t) :
    μ.mass (fun g => t ≤ |(successes I H g : ℚ) - ∑ i ∈ I, r i|) * t^2 ≤
      I.card * (total μ / 4 + ε + ((I.card - 1 : ℕ) : ℚ) * (δ + 2*ε)) :=
  (chebyshev μ _ _ _ ht).trans (correlated_second μ I H r hε hr h₁ h₂)

end ECPoints.Curve.Sampling.Moments

#print axioms ECPoints.Curve.Sampling.Moments.diagonal_le
#print axioms ECPoints.Curve.Sampling.Moments.outside_le
#print axioms ECPoints.Curve.Sampling.Moments.correlated_second
#print axioms ECPoints.Curve.Sampling.Moments.correlated_tail
