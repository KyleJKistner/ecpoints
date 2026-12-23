import MRField.ZetaMass
import MRField.ZetaPsi

/-!
# The size of the smoothed error relative to its limit

We need a uniform power saving. Absolute convergence allows us to
use the values of the signals directly, without estimating derivatives.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.ZetaPrime
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
open NumberField Filter
open scoped Topology
variable (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]

open Real

omit [NumberField.IsTotallyComplex K] in
theorem line_power (t : ℝ) {z : ℂ} (hz : z.re = 1/2) :
    ‖((exp (-t) : ℝ) : ℂ)^z‖ = exp (-t/2) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (exp_pos _),hz,
    Real.rpow_def_of_pos (exp_pos _),Real.log_exp]
  congr 1
  ring

theorem signal_delta (h : OnLine K) (w : Spectrum K) {t : ℝ} (ht : 0 ≤ t) :
    ‖w.signal (exp (-t)) - w.signal 0‖ ≤ (2 * exp (-t/2)) * w.mass := by
  let z := w.z
  let x := (exp (-t) : ℂ)
  have h₁ := line_power t (h w)
  have h₂ := line_power t (z := 1-w.z) (by rw [Complex.sub_re,Complex.one_re,h w]; norm_num)
  have h₃ : ‖x‖ ≤ exp (-t/2) := by
    rw [show x = (↑(exp (-t)) : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (by linarith)
  have hb : ‖x^z + x^(1-z) - x‖ ≤ 4 * exp (-t/2) :=
    (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) h₃).trans (by
      change ‖x^w.z‖ + ‖x^(1-w.z)‖ + _ ≤ _
      rw [show x = (↑(exp (-t)) : ℂ) from rfl,h₁,h₂]
      linarith [exp_pos (-t/2)]))
  have he : w.signal (exp (-t)) - w.signal 0 = (x^z + x^(1-z) - x) / (2*z*(1-z)) := by
    rw [Spectrum.signal,Spectrum.signal,← sub_div,Complex.ofReal_zero,
      Complex.zero_cpow w.ne,Complex.zero_cpow w.one_sub_ne]
    unfold x z
    ring
  rw [he,norm_div,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,Spectrum.mass]
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans_eq (by unfold z; ring)

def massFactor := 6 * (2 + |(Complex.digamma 2).re|)

theorem waves_delta (h : OnLine K) {t : ℝ} (ht : 0 ≤ t) :
    |(waves K (exp (-t))).re - (waves K 0).re| ≤
      2 * exp (-t/2) * (massFactor * scale K) := by
  have hx : exp (-t) ∈ Moments.I :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (by linarith)⟩
  have h₀ : (0:ℝ) ∈ Moments.I := ⟨le_rfl,zero_le_one⟩
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  exact (((waves_sum K hx).sub (waves_sum K h₀)).norm_le_of_bounded
    ((summable_mass K).hasSum.mul_left (2 * exp (-t/2))) (fun w => signal_delta K h w ht)).trans
    (mul_le_mul_of_nonneg_left (uniform_mass K h) (by positivity))

def offsetFactor := 1 + |Real.eulerMascheroniConstant| + |Real.log (2*Real.pi)|

theorem offset_factor_pos : 0 < offsetFactor := by unfold offsetFactor; positivity

theorem offset_bound : |offsetTerm K| ≤ offsetFactor * scale K := by
  have hd := d_pos K
  have hr := rdLog_nonneg K
  obtain ⟨h₁,h₂,h₃⟩ := scale_bounds K
  rw [offsetTerm,C,k_complex,Nat.cast_one,div_one,← mul_sub,abs_mul,abs_of_pos (half_pos hd)]
  apply (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add le_rfl (abs_sub (rdLog K) (Real.log (2*π))))) (half_pos hd).le).trans
  rw [abs_of_nonneg hr]
  unfold offsetFactor
  have h₄ := mul_le_mul_of_nonneg_right h₂ (abs_nonneg Real.eulerMascheroniConstant)
  have h₅ := mul_le_mul_of_nonneg_right h₂ (abs_nonneg (Real.log (2*π)))
  nlinarith [mul_nonneg hd.le (abs_nonneg Real.eulerMascheroniConstant),
    mul_nonneg hd.le (abs_nonneg (Real.log (2*π)))]

end MRField.ZetaPrime
#print axioms MRField.ZetaPrime.waves_delta
