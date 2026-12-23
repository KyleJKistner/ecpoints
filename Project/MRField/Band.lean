import MRField.Cyclo

/-!
# An elementary consequence of the degree-one prime ideal theorem
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Finset Real Prime.PIT
open scoped Topology

def band (m : ℕ) := primes m \ primes (m/16)
def count (K : Type) [Field K] [NumberField K] (m : ℕ) : ℝ :=
  ∑ p ∈ primes m, ((ones K p).card : ℝ)

theorem in_band {m : ℕ} {p : Nat.Primes} :
    p ∈ band m ↔ p.val ≤ m ∧ m/16 < p.val := by
  simp [band,mem_primes]

theorem smaller : Tendsto (fun m : ℕ => m / 16) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (a * 16)] with m hm
  omega

theorem log_half (m : ℕ) (hm : 512 ≤ m) : log m ≤ 2 * log (m/16 : ℕ) := by
  have h : m ≤ (m/16)^2 := by
    have : 32 ≤ m/16 := by omega
    nlinarith [show m ≤ 16 * (m/16) + 15 by omega]
  have p : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  simpa [log_pow] using log_le_log p (Nat.cast_le (α := ℝ) |>.mpr h)

theorem band_bound (K : Type) [Field K] [NumberField K] :
    ∀ᶠ m : ℕ in atTop, (m:ℝ) / 2 ≤ log m * ∑ p ∈ band m, ((ones K p).card : ℝ) := by
  have h : ∀ᶠ m : ℕ in atTop, 3/4 * m ≤ log m * count K m ∧
      log m * count K m ≤ 2 * m := by
    filter_upwards [(mean K).eventually (lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num)),
      (mean K).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),eventually_gt_atTop 0]
      with m hl hu hm
    have hp : 0 < (m:ℝ) := by exact_mod_cast hm
    change 3/4 < log m / m * count K m at hl
    change log m / m * count K m < 2 at hu
    rw [div_mul_eq_mul_div,lt_div_iff₀ hp] at hl
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp] at hu
    exact ⟨hl.le,hu.le⟩
  filter_upwards [h,smaller.eventually h,eventually_ge_atTop 512] with m h₁ h₂ hm
  have sub : primes (m/16) ⊆ primes m := fun p hp =>
    mem_primes.mpr ((mem_primes.mp hp).trans (Nat.div_le_self ..))
  rw [band,sum_sdiff_eq_sub sub,mul_sub]
  have hu := mul_le_mul_of_nonneg_right (log_half m hm)
    (show 0 ≤ count K (m/16) by unfold count; positivity)
  have hi : 16 * ((m/16 : ℕ) : ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.mul_div_le m 16
  change (m:ℝ)/2 ≤ log m * count K m - log m * count K (m/16)
  linarith [h₁.1,h₂.2]

end Primes
end MRField
#print axioms MRField.Primes.band_bound
