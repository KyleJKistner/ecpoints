import Selmer.Trials
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# First and second moments of weighted counts of indicators

Use the archive's finite trial law, whose total mass may be less
than one. No independence is assumed in the second-moment identity.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments
open Selmer.Trials Finset
open scoped Classical

variable {Ω ι : Type*} [Fintype Ω] (μ : Law Ω)

def total := ∑ g, μ.weight g

def sumLaw (X : Ω → ℚ) : ℚ := ∑ g, μ.weight g * X g

def mark (A : Ω → Prop) (x : Ω) : ℚ := if A x then 1 else 0

theorem sum_marks (A : Ω → Prop) : sumLaw μ (mark A) = μ.mass A := by
  simp only [sumLaw,mark,Law.mass,mul_ite,mul_one,mul_zero]

theorem sum_pairs (A B : Ω → Prop) :
    sumLaw μ (fun x => mark A x * mark B x) = μ.mass (fun x => A x ∧ B x) := by
  rw [← sum_marks]
  apply congrArg (sumLaw μ)
  funext x
  by_cases h : A x <;> simp [mark,h]

theorem total_nonneg : 0 ≤ total μ := sum_nonneg fun _ _ => μ.nonneg _

theorem sum_index (I : Finset ι) (X : ι → Ω → ℚ) :
    sumLaw μ (fun g => ∑ i ∈ I, X i g) = ∑ i ∈ I, sumLaw μ (X i) := by
  simp only [sumLaw,mul_sum]
  exact sum_comm

theorem sum_scale (b : ℚ) (X : Ω → ℚ) :
    sumLaw μ (fun g => b * X g) = b * sumLaw μ X := by
  rw [sumLaw,sumLaw,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem centered_pair (A B : Ω → Prop) (a b : ℚ) :
    sumLaw μ (fun g => (mark A g - a) * (mark B g - b)) =
      μ.mass (fun g => A g ∧ B g) - b*μ.mass A - a*μ.mass B + a*b*total μ := by
  rw [← sum_pairs,← sum_marks,← sum_marks]
  unfold sumLaw total
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable (I : Finset ι) (H : ι → Ω → Prop) (w r : ι → ℚ)

def score (g : Ω) : ℚ := ∑ i ∈ I, w i * mark (H i) g
def center := ∑ i ∈ I, w i * r i
def spread := ∑ i ∈ I, w i ^ 2 * (r i * (1 - r i))

def cov (i j : ι) : ℚ :=
  μ.mass (fun x => H i x ∧ H j x) - r j * μ.mass (H i) - r i * μ.mass (H j) +
    r i * r j * total μ

theorem first :
    sumLaw μ (score I H w) = ∑ i ∈ I, w i * μ.mass (H i) := by
  unfold score
  rw [sum_index]
  exact sum_congr rfl fun i _ => (sum_scale μ (w i) (mark (H i))).trans
    (congrArg (w i * ·) (sum_marks μ _))

theorem second :
    sumLaw μ (fun g => (score I H w g - center I w r)^2) =
      ∑ i ∈ I, ∑ j ∈ I, w i * w j * cov μ H r i j := by
  let X := fun i g => w i * (mark (H i) g - r i)
  have he (g : Ω) : (score I H w g - center I w r)^2 =
      ∑ i ∈ I, ∑ j ∈ I, X i g * X j g := by
    have h : score I H w g - center I w r = ∑ i ∈ I, X i g := by
      simp only [score,center,X,mul_sub,sum_sub_distrib]
    rw [h,sq,sum_mul_sum]
  simp_rw [he]
  rw [sum_index]
  apply sum_congr rfl
  intro i _
  rw [sum_index]
  apply sum_congr rfl
  intro j _
  dsimp only [X,cov]
  rw [← centered_pair,← sum_scale]
  exact congrArg (sumLaw μ) (funext fun _ => mul_mul_mul_comm _ _ _ _)


theorem chebyshev (X : Ω → ℚ) (u t : ℚ) (ht : 0 ≤ t) :
    μ.mass (fun g => t ≤ |X g - u|) * t^2 ≤ sumLaw μ (fun g => (X g-u)^2) := by
  rw [Law.mass,sum_mul,sumLaw]
  refine sum_le_sum (fun g _ => ?_)
  split
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ (μ.nonneg g)
    simpa only [sq_abs] using pow_le_pow_left₀ ht h 2
  · rw [zero_mul]
    exact mul_nonneg (μ.nonneg g) (sq_nonneg _)

theorem spread_le :
    spread I w r ≤ (∑ i ∈ I, w i ^ 2) / 4 := by
  rw [spread,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [sq_nonneg (r i - 1/2)]

def successes (g : Ω) : ℕ := (I.filter fun i => H i g).card

omit [Fintype Ω] in
theorem score_one (g : Ω) :
    score I H (fun _ => 1) g = (successes I H g : ℚ) := by
  rw [score,successes]
  simp only [mark,one_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem spread_one :
    spread I (fun _ => 1) r ≤ I.card / (4 : ℚ) := by
  simpa only [one_pow,sum_const,nsmul_eq_mul,mul_one] using
    spread_le I (fun _ => 1) r

end ECPoints.Curve.Sampling.Moments

#print axioms ECPoints.Curve.Sampling.Moments.first
#print axioms ECPoints.Curve.Sampling.Moments.second
#print axioms ECPoints.Curve.Sampling.Moments.chebyshev
#print axioms ECPoints.Curve.Sampling.Moments.spread_le
#print axioms ECPoints.Curve.Sampling.Moments.score_one
#print axioms ECPoints.Curve.Sampling.Moments.spread_one
