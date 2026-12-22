import Bridge.ConductorConditionalFourier

/-!
# Two finite laws with arbitrary common spectrum, including the trivial mode
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
open Filter Finset
open scoped Topology Classical



open ECPoints.Conductor
variable {A B L : Type*} [CommGroup L] [Fintype L]

def transform (s : Finset A) (f : A → L) (ψ : Frequency L) : ℂ :=
  ∑ x ∈ s, ψ (Additive.ofMul (f x))

def count (s : Finset A) (f : A → L) (v : L) : ℝ :=
  (s.filter (fun x => f x = v)).card

theorem inversion (s : Finset A) (f : A → L) (v : L) :
    (∑ ψ : Frequency L, ψ (-Additive.ofMul v) / (Fintype.card L : ℂ) * transform s f ψ) =
      (count s f v : ℂ) := by
  have hv : (Fintype.card L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : (∑ ψ : Frequency L, transform s f ψ * ψ (-Additive.ofMul v)) =
      (count s f v : ℂ) * Fintype.card L := by
    simp only [transform,Finset.sum_mul,← AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero]
    simp [← Finset.sum_filter,count]
  simp_rw [div_mul_eq_mul_div,mul_comm _ (transform s f _)]
  rw [← Finset.sum_div,h,mul_div_cancel_right₀ _ hv]

theorem comparison (s : Finset A) (f : A → L) (t : Finset B) (g : B → L)
    (v : L) (c : ℝ) {err : ℝ}
    (main : ∀ ψ, ‖transform s f ψ - (c : ℂ) * transform t g ψ‖ ≤ err) :
    |count s f v - c * count t g v| ≤ err := by
  have he := (norm_nonneg _).trans (main 0)
  have hc : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := fourier_absolute_error (Finset.univ : Finset (Frequency L))
    (fun ψ => ψ (-Additive.ofMul v) / (Fintype.card L : ℂ))
    (transform s f) (fun ψ => (c : ℂ) * transform t g ψ) he
    (by simp [AddChar.norm_apply,Frequency,hc]) (fun ψ _ => main ψ)
  simp_rw [mul_left_comm _ (c : ℂ),← Finset.mul_sum] at h
  rw [inversion,inversion,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.inversion
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.comparison
