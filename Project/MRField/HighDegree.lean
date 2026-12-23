import MRField.Budget
import MRField.SinglePoint
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The weight of large primes of residue degree above one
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
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {n : ℕ} {S D : Finset (FinPlace K)}

open Euler
variable {U δ X H : ℝ} {i J : ℕ}

def higher (U : ℝ) (v : FinPlace K) : Prop := U < q v ∧ v.f ≠ 1

theorem rational_sum (hX : 1 ≤ X) (h : ∀ v ∈ D, q v ≤ X) :
    (∑ v ∈ D, (v.resPrime.val:ℝ)⁻¹) ≤ degree K * (1 + log X) := by
  have hi : ∀ v ∈ D, v.resPrime.val ∈ Icc 1 ⌊X⌋₊ :=
    fun v hv => mem_Icc.mpr ⟨v.resPrime.property.pos,Nat.le_floor ((q_base v).trans (h v hv))⟩
  have hb := harmonic_floor_le_one_add_log X hX
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (degree_pos K).le)
  rw [← sum_fiberwise_of_maps_to' hi (fun a => (a:ℝ)⁻¹),mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  let B := D.filter (fun v => v.resPrime.val = p)
  by_cases hB : B.Nonempty
  · obtain ⟨v,hv⟩ := hB
    have : Fact p.Prime := ⟨(mem_filter.mp hv).2 ▸ v.resPrime.property⟩
    have hs : B ⊆ pPlaces K p := fun _ hv => mem_pPlaces.mpr (mem_filter.mp hv).2
    exact Nat.cast_le.mpr ((card_le_card hs).trans (card_pPlaces_le K p))
  change (B.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hB,card_empty,Nat.cast_zero]
  exact (degree_pos _).le

theorem down_weight (v : FinPlace K) (h : higher U v) (hd : 0 < δ) (hu : 1 ≤ δ^2*U) :
    (q v)⁻¹ ≤ δ * (v.resPrime.val:ℝ)⁻¹ := by
  have hf : 2 ≤ v.f := by have := v.f_pos; have := h.2; omega
  have hp : (v.resPrime.val:ℝ)^2 ≤ q v := by
    rw [q,v.absNorm_eq,Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast v.resPrime.property.pos) hf
  have hq := zero_lt_one.trans (large v)
  have hb : (v.resPrime.val:ℝ)^2 ≤ (δ * q v)^2 := by
    rw [mul_pow]
    have hc := hu.trans (mul_le_mul_of_nonneg_left h.1.le (sq_nonneg δ))
    nlinarith only [hp,mul_le_mul_of_nonneg_right hc hq.le]
  have hp' : 0 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.property.pos
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hq hp',one_mul]
  exact le_of_sq_le_sq hb (mul_pos hd hq).le

theorem high_sum (hX : 1 ≤ X) (h : ∀ v ∈ D, q v ≤ X)
    (hw : ∀ v ∈ D, w n v ≤ n) (hd : 0 < δ) (hu : 1 ≤ δ^2*U) :
    reciprocal q (w n) (D.filter (higher U)) ≤ n * δ * (degree K * (1 + log X)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rational_sum hX (D := D.filter (higher U)) fun v hv => h v (mem_filter.mp hv).1)
    (by positivity : 0 ≤ (n:ℝ)*δ))
  rw [reciprocal,mul_sum]
  apply sum_le_sum
  intro v hv
  rw [div_eq_mul_inv,mul_assoc (n:ℝ)]
  exact mul_le_mul (hw _ (mem_filter.mp hv).1) (down_weight v (mem_filter.mp hv).2 hd hu)
    (inv_nonneg.mpr (zero_lt_one.trans (large v)).le) (Nat.cast_nonneg _)

end Primes
end MRField
#print axioms MRField.Primes.high_sum
