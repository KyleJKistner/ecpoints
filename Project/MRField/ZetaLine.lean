import MRField.ZetaExplicit
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind

/-!
# Identifying the zeros of the completed function

The two formulas agree first on the positive real axis and then
throughout the open right half-plane by uniqueness.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.ZetaPrime
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
open NumberField Filter
open scoped Topology
variable (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]

open OAI.NumberTheory.Transcendence
open scoped ENNReal

omit [NumberField.IsTotallyComplex K] in
lemma weight_series {x : ℝ} (hx : 1 < x) :
    HasSum (fun i : II K => ((Real.exp (-x * Real.log (Ideal.absNorm i.val)) : ℝ) : ℂ))
      (dedekindZeta K x) := by
  have hs : 1 < (x:ℂ).re := hx
  have h := Artin.Dedekind.weight_sum K hs
  let f : II K → Ideal (𝓞 K) := Subtype.val
  have hi : Function.Injective f := Subtype.val_injective
  have hz (I) (hI : I ∉ Set.range f) : Artin.Dedekind.weight K x I = 0 := by
    have he : I = 0 := by
      by_contra hn
      exact hI ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hn⟩,rfl⟩
    have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    rw [Artin.Dedekind.weight,he,map_zero,Nat.cast_zero,Complex.zero_cpow (neg_ne_zero.mpr hn)]
  apply (hi.hasSum_iff hz).mpr h |>.congr_fun
  intro i
  have hn : (Ideal.absNorm i.val : ℂ) ≠ 0 := by
    rw [Ne,Nat.cast_eq_zero,Ideal.absNorm_eq_zero_iff]
    exact mem_nonZeroDivisors_iff_ne_zero.mp i.property
  symm
  change (Ideal.absNorm i.val : ℂ) ^ (-(x:ℂ)) = _
  rw [Complex.cpow_def_of_ne_zero hn,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_log (Nat.cast_nonneg _),Complex.ofReal_natCast,mul_comm]

lemma real_series {x : ℝ} (hx : 1 < x) :
    dedekindZeta K x = Complex.exp (logits K x) := by
  let f := fun i : II K => Real.exp (-x * Real.log (Ideal.absNorm i.val))
  have hf (i) : 0 ≤ f i := (Real.exp_pos _).le
  have hs := weight_series K hx
  have hsum := Complex.hasSum_re hs
  simp only [Complex.ofReal_re] at hsum
  change HasSum f _ at hsum
  have hval : dedekindZeta K x = ((∑' i, f i : ℝ) : ℂ) :=
    hs.unique (Complex.hasSum_ofReal.mpr hsum.summable.hasSum)
  have hm := (moment_mellin K (zero_lt_one.trans hx)).symm.trans (moment_form K hx)
  have ha := infFactor_pos K (zero_lt_one.trans hx)
  rw [ENNReal.ofReal_mul ha.le,ENNReal.mul_right_inj
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top] at hm
  have he : ∑' i, f i = Real.exp (logits K x).re := by
    apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf) (Real.exp_pos _).le).mp
    rw [ENNReal.ofReal_tsum_of_nonneg hf hsum.summable]
    exact hm
  rw [hval,he,Complex.ofReal_exp,(sum_real_logits K hx).2]

lemma identify {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → g s = (s-1)*dedekindZeta K s)
    {s : ℂ} (hs : 0 < s.re) : xi K s = regular K s * g s := by
  have hd : DifferentiableOn ℂ (fun z => regular K z * g z) {z | 0 < z.re} :=
    fun z hz => ((regular_jet K hz).hd.differentiableAt.mul (hg z)).differentiableWithinAt
  have h₂ : 0 < ((2 : ℝ) : ℂ).re := by norm_num
  refine ((xi_entire K).differentiableOn.analyticOnNhd (DirSeries.half_open 0)).eqOn_of_preconnected_of_frequently_eq
    (hd.analyticOnNhd (DirSeries.half_open 0)) (DirSeries.half_conn 0)
    (z₀ := ((2:ℝ) : ℂ)) h₂ (axis_freq _ 2 ?_) hs
  intro x hx
  have hx' := one_lt_two.trans hx
  have h : 1 < (x:ℂ).re := hx'
  rw [formula K h,form,he _ h,real_series K hx',mul_assoc]

def OnLine := ∀ w : Spectrum K, w.z.re = 1/2

theorem onLine_of_continuation {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → g s = (s-1)*dedekindZeta K s)
    (hz : ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1/2) : OnLine K := by
  intro w
  have h := w.root
  have hw := w.strip
  rw [identify K hg he hw.1] at h
  exact hz w.z hw.1 hw.2 ((mul_eq_zero.mp h).resolve_left (regular_jet K hw.1).nz)

end MRField.ZetaPrime
#print axioms MRField.ZetaPrime.onLine_of_continuation
