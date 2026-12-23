/-
Derived from OAI/NumberTheory/RankCircuits/Analytic/Zeta/Mellin.lean
at OpenAI math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
Modified for the prime-ideal sum with varying inertia degrees over totally
complex fields, without a normality assumption over the rationals.
See OpenAI-LICENSE.txt and OpenAI-SOURCE.txt.
-/
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Mellin

@[expose] public section
noncomputable section

namespace MRField.ZetaPrime

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta

open Real Set MeasureTheory NumberField Module
open scoped ENNReal
variable (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]

lemma mult_k (w : InfinitePlace K) : w.mult * k K = 2 := by
  rw [k_complex, IsTotallyComplex.mult_eq,mul_one]

lemma copies_eq : (copies K : ℝ) = d K * k K / 2 := by
  rw [eq_div_iff (by norm_num)]
  unfold d copies
  norm_cast
  rw [← InfinitePlace.sum_mult_eq, Finset.sum_mul]
  simp [k_complex]

lemma mult_val (w : InfinitePlace K) : (w.mult : ℝ) = 2 / k K := by
  rw [eq_div_iff (k_pos K).ne']
  exact_mod_cast mult_k K w

lemma cell_mellin (J : FI K) {s : ℝ} (hs : 0 < s) :
    (∫ y : Y K, exp (s * deg J y) * Point.weight y) =
      infFactor K s * exp (s * mass J) := by
  let r := 2*π / k K
  have hr : 0 < r := by have := k_pos K; unfold r; positivity
  let a := s / k K
  have ha : 0 < a := div_pos hs (k_pos K)
  let c := s * (offset K + mass J)
  have cell (y) : exp (s * deg J y) * Point.weight y = exp c *
      ∏ w, exp (2*a*y w - r*(exp (y w))^2) := by
    rw [Point.weight, ← exp_add, ← exp_sum, ← exp_add, deg,
      mul_add, add_assoc, sumArch, sumArch,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun w _ ↦ by rw [mult_val]; unfold a r; ring
  simp_rw [cell]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (f := fun (_ : InfinitePlace K) x ↦ exp (2*a*x - r*(exp x)^2))]
  rw [Finset.prod_const, Finset.card_univ, log_integral ha hr, mul_div_assoc, mul_pow,
    ← exp_nat_mul, ← mul_assoc, ← exp_add, infFactor, mul_right_comm (exp (C K * s)),
    ← exp_add]
  congr 2
  rw [← copies, copies_eq]
  unfold c a r C offset d
  have := k_pos K
  field_simp; ring

open Classical in
lemma cell_charge (J : FI K) {s : ℝ} (hs : 0 < s) :
    (∫⁻ y : Y K, ep (s * Point.b ⟨J,y⟩) * Point.W ⟨J,y⟩) =
      if 1 ≤ J then ENNReal.ofReal (infFactor K s) * ep (s * mass J) else 0 := by
  simp only [Point.W]
  split
  · have hi : Integrable (fun y ↦ exp (s * deg J y) * Point.weight y) := by
      by_contra hn
      exact (mul_pos (infFactor_pos K hs) (exp_pos _)).ne'
        ((cell_mellin K J hs).symm.trans (integral_undef hn))
    rw [ep, ← ENNReal.ofReal_mul (infFactor_pos K hs).le, ← cell_mellin K J hs,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (exp_pos _).le (exp_pos _).le)]
    simp_rw [ENNReal.ofReal_mul (exp_pos _).le]
    rfl
  · simp

lemma moment_mellin {s : ℝ} (hs : 0 < s) :
    moment K s = ENNReal.ofReal (infFactor K s) *
      ∑' I : II K, ep (-s * log (Ideal.absNorm I.val)) := by
  classical
  rw [moment, lintegral_charge K (show Measurable (fun t ↦ ep (s*t)) by fun_prop),
    Point.integrate
      ((continuous_ep.measurable.fun_comp
        (measurable_const.fun_mul Point.meas_b)).fun_mul Point.meas_W)]
  simp_rw [cell_charge K _ hs]
  refine (tsum_entire K (fun J ↦ ENNReal.ofReal (infFactor K s) *
    ep (s * mass J))).trans ?_
  simp_rw [entire_mass, mul_neg, neg_mul, ENNReal.tsum_mul_left]

end MRField.ZetaPrime
