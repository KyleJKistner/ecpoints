import MRField.ZetaWave

/-!
# Uniform control of the integrated prime sum

The first estimate follows the difference identity in
OAI/NumberTheory/RankCircuits/Analytic/Zeta/Psi.lean (Apache-2.0,
25d68c071b4859f800ddbe07a3d51f37830104d2).
The constant in the second estimate is independent of the field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.ZetaPrime
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
open NumberField Filter
open scoped Topology
variable (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]

open Real Set

theorem error_at {A : ℝ} (hA : 0 < A)
    (h : ∀ x ∈ Moments.I, |arch 1 x - arch 1 0| ≤ A*x*(1+|log x|))
    {t : ℝ} (ht : 0 ≤ t) :
    |err K t - ((waves K (exp (-t))).re - (offsetTerm K + d K/2 * arch 1 0))| ≤
      (1 + |offsetTerm K| + d K/2 * A) * exp (-t) * (1+t) := by
  have hd : 0 < d K/2 := half_pos (d_pos K)
  have hx : exp (-t) ∈ Ioc 0 1 := ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  rw [explicit K hx, Complex.ofReal_re, log_exp,k_complex]
  have he := h _ (Ioc_subset_Icc_self hx)
  rw [log_exp, abs_neg, abs_of_nonneg ht] at he
  have hm := abs_le.mp he
  rw [abs_le]
  constructor <;> cash only [ht,hx.1,hd,hm,d K / 2, |offsetTerm K| * exp (-t)] unfold [err]

theorem mass_factor_pos : 0 < massFactor := by unfold massFactor; positivity

theorem uniform_error :
    ∃ B : ℝ, 0 < B ∧ ∀ (L : Type) [Field L] [NumberField L] [NumberField.IsTotallyComplex L],
      OnLine L → ∃ c : ℝ, ∀ t : ℝ, 0 ≤ t →
        |err L t - c| ≤ B * scale L * exp (-t/2) * (1+t) := by
  obtain ⟨A,hA,h⟩ := arch_small (k := 1) one_pos
  have ho := offset_factor_pos
  have hm := mass_factor_pos
  refine ⟨1 + offsetFactor + A + 2 * massFactor, by positivity,
    fun L _ _ _ hL => ⟨(waves L 0).re - (offsetTerm L + d L/2 * arch 1 0), fun t ht => ?_⟩⟩
  obtain ⟨h₁,h₂,_⟩ := scale_bounds L
  have hsc := scale_pos L
  have hd := d_pos L
  have hw := waves_delta L hL ht
  have he := error_at L hA h ht
  have hc : 1 + |offsetTerm L| + d L/2 * A ≤ (1 + offsetFactor + A) * scale L := by
    nlinarith [offset_bound L, mul_le_mul_of_nonneg_right h₂ hA.le]
  apply (abs_sub_le _ ((waves L (exp (-t))).re - (offsetTerm L + d L/2 * arch 1 0)) _).trans
  rw [sub_sub_sub_cancel_right]
  refine (add_le_add he hw).trans ?_
  calc
    _ ≤ (1 + offsetFactor + A) * scale L * exp (-t/2) * (1+t) +
        2 * exp (-t/2) * (massFactor * scale L) * (1+t) := by
      apply add_le_add
      · gcongr
        linarith
      · exact le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring

end MRField.ZetaPrime
#print axioms MRField.ZetaPrime.uniform_error
