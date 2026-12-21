import Bridge.ProcyclicSamplingMoments

/-!
# One aggregate test per statistic

A weighted count needs only a bound for its centered second moment.
One lower bound for the weighted sum of individual masses and one
upper bound on the weighted sum of joint masses suffice. No positivity
of the weights, independence or pointwise control is required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments
open Selmer.Trials Finset
open scoped Classical

variable {Ω ι : Type*} [Fintype Ω] (μ : Law Ω)

/-- An unnormalized budget for squared error about a deterministic prediction. -/
def Risk (X : Ω → ℚ) (u b : ℚ) : Prop := sumLaw μ (fun g => (X g - u)^2) ≤ b

variable {μ} {X : Ω → ℚ} {u b x y e t : ℚ}

theorem Risk.mono (r : Risk μ X u b) (le : b ≤ y) : Risk μ X u y := le_trans r le

theorem Risk.congr (r : Risk μ X u b) {Y : Ω → ℚ} (h : ∀ g, X g = Y g) :
    Risk μ Y u b := by
  rw [← funext h]
  exact r

theorem Risk.tail (r : Risk μ X u b) (ht : 0 ≤ t) :
    μ.mass (fun g => t ≤ |X g - u|) * t^2 ≤ b :=
  (chebyshev μ X u t ht).trans r

theorem central_raw (μ : Law Ω) (X : Ω → ℚ) (u : ℚ) :
    sumLaw μ (fun g => (X g - u)^2) =
      sumLaw μ (fun g => X g ^ 2) - 2*u * sumLaw μ X + u^2 * total μ := by
  unfold sumLaw total
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem Risk.of_raw (hu : 0 ≤ u)
    (h₁ : u * total μ - sumLaw μ X ≤ x)
    (h₂ : sumLaw μ (fun g => X g ^ 2) - u^2 * total μ ≤ y) :
    Risk μ X u (y + 2 * u * x) := by
  rw [Risk,central_raw]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hu]

theorem Risk.move (r : Risk μ X u b) (h₁ : sumLaw μ X = u * total μ)
    (h : |u - y| ≤ e) : Risk μ X y (b + e^2 * total μ) := by
  have hh : (u-y)^2 * total μ ≤ e^2 * total μ := by
    apply mul_le_mul_of_nonneg_right _ (total_nonneg μ)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [Risk, central_raw, h₁] at r ⊢
  linarith only [r,hh]

theorem raw_pairs (μ : Law Ω) (I : Finset ι) (H : ι → Ω → Prop) (w : ι → ℚ) :
    sumLaw μ (fun g => score I H w g ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, w i * w j * μ.mass (fun g => H i g ∧ H j g) := by
  simpa only [center,cov,mul_zero,zero_mul,sum_const_zero,sub_zero,add_zero] using
    second μ I H w (fun _ => 0)

theorem Risk.of_tests {I : Finset ι} {H : ι → Ω → Prop} {w : ι → ℚ}
    (hu : 0 ≤ u)
    (h₁ : u * total μ - ∑ i ∈ I, w i * μ.mass (H i) ≤ x)
    (h₂ : (∑ i ∈ I, ∑ j ∈ I, w i * w j * μ.mass (fun g => H i g ∧ H j g)) -
      u^2 * total μ ≤ y) :
    Risk μ (score I H w) u (y + 2 * u * x) :=
  Risk.of_raw hu (by rw [first]; exact h₁) (by rw [raw_pairs]; exact h₂)

theorem Risk.of_cov {I : Finset ι} {H : ι → Ω → Prop} {w r : ι → ℚ}
    (h : (∑ i ∈ I, ∑ j ∈ I, w i * w j * cov μ H r i j) ≤ b) :
    Risk μ (score I H w) (center I w r) b := by
  rw [Risk,second]
  exact h

end ECPoints.Curve.Sampling.Moments

#print axioms ECPoints.Curve.Sampling.Moments.Risk.tail
#print axioms ECPoints.Curve.Sampling.Moments.Risk.of_raw
#print axioms ECPoints.Curve.Sampling.Moments.Risk.move
#print axioms ECPoints.Curve.Sampling.Moments.raw_pairs
#print axioms ECPoints.Curve.Sampling.Moments.Risk.of_tests
#print axioms ECPoints.Curve.Sampling.Moments.Risk.of_cov
