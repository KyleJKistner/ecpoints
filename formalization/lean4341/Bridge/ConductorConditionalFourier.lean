import Bridge.ConductorConditionalRestriction
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Fourier inversion on the actual width cut, including its trivial frequency. -/
noncomputable section
namespace ECPoints.Conductor
open scoped Classical

variable {Ω A : Type*} [Finite Ω] [CommGroup A] [Fintype A]
  (W : Ω → Prop) (f : Ω → A)

abbrev Frequency (A : Type*) [CommGroup A] := AddChar (Additive A) ℂ

def widthSum (ψ : Frequency A) : ℂ :=
  ∑' x : {x : Ω // W x}, ψ (Additive.ofMul (f x.val))

def widthMean (β : ℝ) (ψ : Frequency A) : ℂ := if ψ = 0 then β else 0

theorem widthSum_inversion (v : A) :
    (∑ ψ : Frequency A, widthSum W f ψ * ψ (-Additive.ofMul v)) =
      (Nat.card {x : {x : Ω // W x} // f x.val = v} : ℂ) * Fintype.card A := by
  let _ := Fintype.ofFinite Ω
  simp only [widthSum, tsum_fintype, Finset.sum_mul, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero]
  simp [← Finset.sum_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem widthMass_fourier_bound (β e : ℝ) (he : 0 ≤ e)
    (h : ∀ ψ : Frequency A,
      ‖widthSum W f ψ / (Nat.card Ω : ℂ) - widthMean β ψ‖ ≤ e) (v : A) :
    |restrictedMass W f v - β / Nat.card A| ≤ e := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h' := fourier_absolute_error (Finset.univ : Finset (Frequency A))
    (fun ψ => ψ (-Additive.ofMul v) / (Fintype.card A : ℂ))
    (fun ψ => widthSum W f ψ / (Nat.card Ω : ℂ)) (widthMean β) he
    (by simp [AddChar.norm_apply, Frequency, hcard]) (fun ψ _ => h ψ)
  have heq : (∑ ψ : Frequency A, ψ (-Additive.ofMul v) / (Fintype.card A : ℂ) *
      (widthSum W f ψ / (Nat.card Ω : ℂ))) = (restrictedMass W f v : ℂ) := by
    simp_rw [div_mul_div_comm, mul_comm _ (widthSum W f _)]
    rw [← Finset.sum_div, widthSum_inversion, restrictedMass_fiber,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_comm _ (Fintype.card A : ℂ), mul_div_mul_left _ _ hne]
  have hmean : (∑ ψ : Frequency A, ψ (-Additive.ofMul v) / (Fintype.card A : ℂ) *
      widthMean β ψ) = ((β / Nat.card A : ℝ) : ℂ) := by
    simp [widthMean, Nat.card_eq_fintype_card, div_eq_mul_inv, mul_comm]
  rw [heq, hmean, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h'
  exact h'

end ECPoints.Conductor
#print axioms ECPoints.Conductor.widthMass_fourier_bound
