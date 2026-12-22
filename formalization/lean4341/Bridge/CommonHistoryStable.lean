import Bridge.ProcyclicPrimeCount

/-!
# Stable event errors bound class function errors without a degree factor
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.FrobeniusAverage
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic


variable {L : Type*} [Group L] [Fintype L]
    {I : Type*} (s : Finset I) (fr : I → L) (μ : ℝ)

def weight (x : L) : ℝ :=
  ((s.filter fun q => fr q = x).card : ℝ) - μ/(Nat.card L:ℝ)

def central (x : L) : ℝ :=
  ∑ g : L, weight s fr μ (g⁻¹ * x * g)

theorem central_conj (x g : L) :
    central s fr μ (g⁻¹ * x * g) = central s fr μ x := by
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  simp [mul_assoc]

section Scalar
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : L → V) (hf : ∀ x g, f (g⁻¹ * x * g) = f x)

omit [Group L] in
theorem weighted_sum :
    ∑ x : L, weight s fr μ x • f x =
      ∑ i ∈ s, f (fr i) - (μ/(Nat.card L:ℝ)) • ∑ x : L, f x := by
  simp only [weight,sub_smul,Finset.sum_sub_distrib,Finset.smul_sum,
    Nat.cast_smul_eq_nsmul,← Finset.sum_const]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

include hf in
theorem central_sum :
    ∑ x : L, central s fr μ x • f x =
      (Nat.card L : ℝ) • (∑ i ∈ s, f (fr i) -
        (μ/(Nat.card L:ℝ)) • ∑ x : L, f x) := by
  rw [← weighted_sum, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul,
    ← Finset.card_univ, ← Finset.sum_const]
  simp only [central,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Fintype.sum_equiv (MulAut.conj g⁻¹).toEquiv
  intro x
  simp only [MulEquiv.toEquiv_eq_coe,MulEquiv.coe_toEquiv,
    MulAut.conj_apply, inv_inv, hf]
end Scalar

theorem central_events {e : ℝ}
    (he : ∀ R : L → Prop, Stable R →
      |((s.filter fun q => R (fr q)).card : ℝ) - μ*portionOf R| ≤ e)
    {R : L → Prop} (hr : Stable R) :
    |∑ x : L, if R x then central s fr μ x else 0| ≤ (Nat.card L:ℝ)*e := by
  let f (x : L) : ℝ := if R x then 1 else 0
  have hf (x g : L) : f (g⁻¹ * x * g) = f x := by simp [f,hr x g]
  have h := central_sum s fr μ f hf
  change (∑ x : L, central s fr μ x • f x) =
    (Nat.card L:ℝ) • ((∑ i ∈ s, if R (fr i) then (1:ℝ) else 0) -
      (μ / Nat.card L) • (∑ x : L, if R x then (1:ℝ) else 0)) at h
  simp only [smul_eq_mul,f,mul_ite,mul_one,mul_zero] at h
  rw [h,abs_mul,Nat.abs_cast,← sum_filter,← sum_filter,sum_const,sum_const]
  simp only [nsmul_eq_mul,mul_one]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  simpa [portionOf,Nat.card_eq_fintype_card,Fintype.card_subtype] using he R hr

theorem central_total {e : ℝ}
    (he : ∀ R : L → Prop, Stable R →
      |((s.filter fun q => R (fr q)).card : ℝ) - μ*portionOf R| ≤ e) :
    (∑ x : L, |central s fr μ x|) ≤ 2 * (Nat.card L:ℝ)*e := by
  have pos := central_events s fr μ he (R := fun x => 0 ≤ central s fr μ x)
    (fun x g => by simp only [central_conj])
  have neg := central_events s fr μ he (R := fun x => central s fr μ x < 0)
    (fun x g => by simp only [central_conj])
  have h (x : ℝ) : |x| = (if 0 ≤ x then x else 0) -
      (if x < 0 then x else 0) := by
    rcases le_or_gt 0 x with hx | hx
    · simp [hx, not_lt.mpr hx,abs_of_nonneg hx]
    · simp [hx, not_le.mpr hx,abs_of_neg hx]
  simp_rw [h,Finset.sum_sub_distrib]
  linarith [(abs_le.mp pos).2,(abs_le.mp neg).1]

def mean (f : L → ℂ) : ℂ := (∑ x, f x) / Nat.card L

/-- A single simultaneous bound for all stable events controls the
complex test at cost 2, uniformly in the order of the group. -/
theorem functional {e B : ℝ}
    (he : ∀ R : L → Prop, Stable R →
      |((s.filter fun q => R (fr q)).card : ℝ) - μ*portionOf R| ≤ e)
    (f : L → ℂ) (hf : ∀ x g, f (g⁻¹ * x * g) = f x)
    (hB : 0 ≤ B) (bound : ∀ x, ‖f x‖ ≤ B) :
    ‖∑ i ∈ s, f (fr i) - μ * mean f‖ ≤ 2 * B * e := by
  have hn : 0 < (Nat.card L:ℝ) := by exact_mod_cast Nat.card_pos
  apply le_of_mul_le_mul_left _ hn
  have hm : (μ : ℂ) * mean f = (μ/(Nat.card L:ℝ)) • ∑ x, f x := by
    simp only [mean,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  have scale (z : ℂ) : (Nat.card L:ℝ)*‖z‖ = ‖(Nat.card L:ℝ) • z‖ := by
    rw [norm_smul,Real.norm_of_nonneg hn.le]
  rw [hm,scale,← central_sum s fr μ f hf]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x : L, |central s fr μ x| * B := by
      refine sum_le_sum fun x _ => ?_
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (bound x) (abs_nonneg _)
    _ = (∑ x : L, |central s fr μ x|) * B := (Finset.sum_mul ..).symm
    _ ≤ 2 * (Nat.card L:ℝ)*e * B :=
      mul_le_mul_of_nonneg_right (central_total s fr μ he) hB
    _ = _ := by ring

#print axioms functional

end ECPoints.Conductor.HaarFinite.FrobeniusAverage
