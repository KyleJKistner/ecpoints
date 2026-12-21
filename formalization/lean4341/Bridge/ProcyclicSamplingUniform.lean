import Bridge.ProcyclicSamplingVariance

/-!
# Finite conditional counting as an archive trial law

The empty condition yields the zero subprobability law. Nonempty
conditions give total mass one.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments
open Selmer.Trials Finset
open scoped Classical

variable {Ω ι : Type*} [Fintype Ω] (μ : Law Ω)

variable (P : Ω → Prop)

theorem weighted_card (b : ℚ) :
    (∑ g, if P g then b else 0) = (Nat.card {g // P g} : ℚ) * b := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]

def uniformOn : Law Ω where
  weight g := if P g then (Nat.card {g // P g} : ℚ)⁻¹ else 0
  nonneg g := by
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  total := by
    rw [weighted_card]
    by_cases h : (Nat.card {g // P g} : ℚ) = 0
    · rw [h,zero_mul]
      exact zero_le_one
    · exact (mul_inv_cancel₀ h).le

theorem uniform_total (h : ∃ g, P g) : total (uniformOn P) = 1 := by
  have : Nonempty {g // P g} := nonempty_subtype.mpr h
  exact (weighted_card P _).trans (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

theorem uniform_mass (Q : Ω → Prop) :
    (uniformOn P).mass Q = (Nat.card {g // P g ∧ Q g} : ℚ) / Nat.card {g // P g} := by
  rw [div_eq_mul_inv,← weighted_card,Law.mass]
  apply sum_congr rfl
  intro g _
  by_cases hp : P g <;> by_cases hq : Q g <;> simp [uniformOn,hp,hq]

theorem uniform_average (X : Ω → ℚ) :
    sumLaw (uniformOn P) X = (∑ g, if P g then X g else 0) / Nat.card {g // P g} := by
  rw [div_eq_inv_mul,mul_sum,sumLaw]
  apply sum_congr rfl
  intro g _
  by_cases h : P g <;> simp [uniformOn,h]

end ECPoints.Curve.Sampling.Moments

#print axioms ECPoints.Curve.Sampling.Moments.weighted_card
#print axioms ECPoints.Curve.Sampling.Moments.uniform_total
#print axioms ECPoints.Curve.Sampling.Moments.uniform_mass
#print axioms ECPoints.Curve.Sampling.Moments.uniform_average
