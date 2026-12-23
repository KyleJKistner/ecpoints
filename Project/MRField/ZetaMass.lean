import MRField.ZetaLine

/-!
# A uniform bound on the sum over zeros

At the real argument 2 the symmetrized logarithmic derivative of
the completed function is a sum of positive terms. On the critical
line it controls the mass in the explicit formula. This avoids
field-dependent constants in a zero-counting estimate.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.ZetaPrime
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
open NumberField Filter
open scoped Topology
variable (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]

open Complex
open scoped ComplexConjugate

omit [NumberField.IsTotallyComplex K] in
theorem compare_zero (h : OnLine K) (w : Spectrum K) :
    w.mass ≤ 6 * (w.fraction 2).re := by
  have he := h w
  have he' : 1 - w.z = conj w.z := by
    apply Complex.ext
    · simp only [sub_re,one_re,conj_re,he]
      norm_num
    · simp
  have hm : w.mass = 1 / (1/4 + w.z.im^2) := by
    rw [Spectrum.mass,he',norm_conj,norm_mul_self_eq_normSq,normSq_apply,he]
    congr 1
    ring
  have hf : (w.fraction 2).re = (3/2) / (9/4 + w.z.im^2) := by
    have ht : (1:ℂ)-2 = -1 := by norm_num
    rw [Spectrum.fraction,ht,div_ofNat_re,sub_re,one_div,one_div,inv_re,inv_re]
    simp only [normSq_apply,sub_re,sub_im,neg_re,neg_im,one_re,one_im,he,
      show (2:ℂ).re = 2 from by norm_num,show (2:ℂ).im = 0 from by norm_num]
    ring_nf
  rw [hm,hf,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg w.z.im]

theorem total_mass (h : OnLine K) :
    ∑' w : Spectrum K, w.mass ≤ 6 * (formGrad K 2).re := by
  have hl := (summable_mass K).hasSum.comp (packet_top K)
  have ht := ((continuous_re.tendsto _).comp
    (partial_limit K (s := 2) (by norm_num))).const_mul 6
  apply le_of_tendsto_of_tendsto hl ht
  filter_upwards with j
  change ∑ w ∈ packet K j, w.mass ≤ 6 * (∑ w ∈ packet K j, w.fraction 2).re
  rw [re_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => compare_zero K h w

omit [NumberField.IsTotallyComplex K] in
lemma positive_pitch : 0 ≤ (pitch K 2).re := by
  have hs : 1 < (2:ℂ).re := by norm_num
  have ht := Complex.hasSum_re (abs_von K hs).hasSum
  rw [pitch,← ht.tsum_eq]
  apply tsum_nonneg
  intro q
  have := von_nonneg K q
  simp [DirSeries.term,Complex.exp_re]
  positivity

def scale (K : Type) [Field K] [NumberField K] : ℝ := 1 + d K * (1 + rdLog K)

omit [NumberField.IsTotallyComplex K] in
theorem scale_pos : 0 < scale K := by
  have := d_pos K
  have := rdLog_nonneg K
  unfold scale
  positivity

omit [NumberField.IsTotallyComplex K] in
theorem scale_bounds :
    1 ≤ scale K ∧ d K ≤ scale K ∧ d K * rdLog K ≤ scale K := by
  have := d_pos K
  have := rdLog_nonneg K
  unfold scale
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem gradient_bound :
    (formGrad K 2).re ≤ (2 + |(digamma 2).re|) * scale K := by
  have hb := positive_pitch K
  obtain ⟨h₁,h₂,h₃⟩ := scale_bounds K
  have hd := d_pos K
  have hl : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hc : C K ≤ scale K/2 := by
    rw [C,k_complex,Nat.cast_one,div_one]
    nlinarith
  have he : (formGrad K 2).re =
      1/2 + (C K + d K / 2 * (digamma 2).re) + 1 - (pitch K 2).re := by
    have ht : (2:ℂ) - 1 = 1 := by norm_num
    rw [formGrad,k_complex,Nat.cast_one,div_one,ht,div_one]
    norm_num [mul_re,div_ofNat_re,div_ofNat_im]
  rw [he]
  have h₄ := mul_le_mul_of_nonneg_left (le_abs_self (digamma 2).re) hd.le
  have h₅ := mul_le_mul_of_nonneg_right h₂ (abs_nonneg (digamma 2).re)
  linarith [mul_nonneg hd.le (abs_nonneg (digamma 2).re)]

theorem uniform_mass (h : OnLine K) :
    ∑' w : Spectrum K, w.mass ≤ (6 * (2 + |(digamma 2).re|)) * scale K := by
  rw [mul_assoc]
  exact (total_mass K h).trans (mul_le_mul_of_nonneg_left (gradient_bound K) (by norm_num))

end MRField.ZetaPrime
#print axioms MRField.ZetaPrime.uniform_mass
