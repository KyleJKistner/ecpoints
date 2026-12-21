import Bridge.ProcyclicSamplingMoments

/-!
# Exact variance and concentration from pairwise tests

Only the one-prime and distinct two-prime marginals enter. The same
calculation allows a signed weight at each tested prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments
open Selmer.Trials Finset
open scoped Classical

variable {Ω ι : Type*} [Fintype Ω] (μ : Law Ω)

variable (I : Finset ι) (H : ι → Ω → Prop) (w r : ι → ℚ)

def Marginals : Prop :=
  ∀ i ∈ I, μ.mass (H i) = r i * total μ

def Pairwise : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → μ.mass (fun g => H i g ∧ H j g) = r i * r j * total μ

variable (h₁ : Marginals μ I H r) (h₂ : Pairwise μ I H r)
include h₁

theorem first_exact : sumLaw μ (score I H w) = center I w r * total μ := by
  rw [first,center,sum_mul]
  exact sum_congr rfl fun i hi => by rw [h₁ i hi,mul_assoc]

theorem cov_self (i : ι) (hi : i ∈ I) :
    cov μ H r i i = r i * (1-r i) * total μ := by
  simp only [cov,and_self,h₁ i hi]
  ring

include h₂
theorem cov_other (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) (ne : i ≠ j) :
    cov μ H r i j = 0 := by
  rw [cov,h₂ i hi j hj ne,h₁ i hi,h₁ j hj]
  ring

theorem variance_exact :
    sumLaw μ (fun g => (score I H w g - center I w r)^2) = spread I w r * total μ := by
  rw [second,spread,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi,cov_self μ I H r h₁ i hi]
  · ring
  · intro j hj hji
    rw [cov_other μ I H r h₁ h₂ i hi j hj (Ne.symm hji),mul_zero]

theorem weighted_tail (t : ℚ) (ht : 0 ≤ t) :
    μ.mass (fun g => t ≤ |score I H w g - center I w r|) * t^2 ≤ spread I w r * total μ :=
  (chebyshev μ (score I H w) _ _ ht).trans_eq (variance_exact μ I H w r h₁ h₂)

theorem count_tail (t : ℚ) (ht : 0 ≤ t) :
    μ.mass (fun g => t ≤ |(successes I H g : ℚ) - ∑ i ∈ I, r i|) * t^2 ≤
      (I.card / (4 : ℚ)) * total μ := by
  have h := (weighted_tail μ I H (fun _ => 1) r h₁ h₂ t ht).trans
    (mul_le_mul_of_nonneg_right (spread_one I r) (total_nonneg μ))
  simpa only [score_one,center,one_mul] using h

end ECPoints.Curve.Sampling.Moments

#print axioms ECPoints.Curve.Sampling.Moments.first_exact
#print axioms ECPoints.Curve.Sampling.Moments.cov_self
#print axioms ECPoints.Curve.Sampling.Moments.cov_other
#print axioms ECPoints.Curve.Sampling.Moments.variance_exact
#print axioms ECPoints.Curve.Sampling.Moments.weighted_tail
#print axioms ECPoints.Curve.Sampling.Moments.count_tail
