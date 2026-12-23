import MRField.SlotScale

/-!
# Size of conditioned prime intervals

A prescription at linearly many old places costs an exponential
factor. Even after this loss the number of options dominates every
fixed exponential.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Sampling
open Euler Real
variable {H D Y U : ℝ} {J i : ℕ}

theorem threshold_large (hh : 2 ≤ H) (hj : 0 < J) (hd : 1 ≤ D) :
    ∀ᶠ i : ℕ in atTop, D^i ≤ threshold H i J := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt D (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [(quotient_grows hj).eventually (eventually_ge_atTop (8 + r * J))]
    with i hi
  change 8 + r * J ≤ i / J at hi
  have hl : i < (i/J+1)*J := (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self _)
  have he : r*i ≤ 2^(i/J) := by
    apply le_trans _ (growth_square _ (by omega : 8 ≤ i/J))
    calc
      _ ≤ r*((i/J+1)*J) := Nat.mul_le_mul_left _ hl.le
      _ = (r*J)*(i/J+1) := by ring
      _ ≤ (i/J+1)^2 := by rw [sq]; gcongr; omega
  refine le_trans (pow_le_pow_left₀ (zero_le_one.trans hd) hr.le i) ?_
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he).trans
    (pow_le_pow_left₀ (by norm_num) hh _)

def Ample (U D : ℝ) (i : ℕ) : Prop :=
  ∀ Y : ℝ, U ≤ Y → 1 < Y ∧ log Y * D^i ≤ width i * Y / 2

theorem ample_of_big (hd : 1 ≤ D) (hi : 1 ≤ i)
    (hu : ((32 * D)^2)^i ≤ U) : Ample U D i := by
  intro Y hY
  have hd₀ := zero_lt_one.trans_le hd
  have hd₁ : 1 < 32 * D := by linarith
  have hy : 1 < Y := lt_of_lt_of_le (one_lt_pow₀ (one_lt_pow₀ hd₁ (by decide))
    (show i ≠ 0 by omega)) (hu.trans hY)
  have hy₀ := zero_lt_one.trans hy
  have hs : (32 * D)^i ≤ √Y := by
    rw [le_sqrt (by positivity) hy₀.le,← pow_mul,mul_comm i,pow_mul]
    exact hu.trans hY
  have hs' : 4 * D^i * ((2:ℝ)^i)^3 ≤ √Y := by
    refine le_trans ?_ hs
    rw [show (32:ℝ) = 4 * 2^3 by norm_num,mul_pow,mul_pow,← pow_mul,← pow_mul,
      mul_comm 3,pow_mul]
    have h₄ : (4:ℝ) ≤ 4^i := le_self_pow₀ (by norm_num) (by omega)
    calc
      _ ≤ 4^i * D^i * ((2:ℝ)^i)^3 := by gcongr
      _ = _ := by ring
  have hl : log Y ≤ 2 * √Y := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hy₀)
    rw [log_sqrt hy₀.le] at h
    linarith
  refine ⟨hy,?_⟩
  rw [width,inv_pow,le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_inv_mul_iff₀ (by positivity)]
  calc
    _ ≤ ((2:ℝ)^i)^3 * (2 * √Y * D^i * 2) := by gcongr
    _ = (4 * D^i * ((2:ℝ)^i)^3) * √Y := by ring
    _ ≤ √Y * √Y := by gcongr
    _ = Y := mul_self_sqrt hy₀.le

theorem eventually_ample (hh : 2 ≤ H) (hj : 0 < J) (hd : 1 ≤ D) :
    ∀ᶠ i : ℕ in atTop, Ample (threshold H i J) D i := by
  have h : 1 ≤ (32 * D)^2 := one_le_pow₀ (by linarith)
  filter_upwards [threshold_large hh hj h,eventually_ge_atTop 1] with i hi hi'
  exact ample_of_big hd hi' hi

end Sampling
end MRField
#print axioms MRField.Sampling.eventually_ample
