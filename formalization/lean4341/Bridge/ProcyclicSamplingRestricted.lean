import Bridge.ProcyclicSamplingUniform

/-!
# The original counting weights restricted to an event

This keeps the total mass of a width slice rather than renormalizing.
All statements remain meaningful when that width does not occur.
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

def restrictedLaw : Law Ω where
  weight g := if P g then (Nat.card Ω : ℚ)⁻¹ else 0
  nonneg g := by
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  total := by
    rw [weighted_card,← div_eq_mul_inv]
    have h : Nat.card {g // P g} ≤ Nat.card Ω :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem restricted_total :
    total (restrictedLaw P) = (Nat.card {g // P g} : ℚ) / Nat.card Ω := by
  rw [div_eq_mul_inv]
  exact weighted_card P _

theorem restricted_mass (Q : Ω → Prop) :
    (restrictedLaw P).mass Q = (Nat.card {g // P g ∧ Q g} : ℚ) / Nat.card Ω := by
  rw [div_eq_mul_inv,← weighted_card,Law.mass]
  apply sum_congr rfl
  intro g _
  by_cases hp : P g <;> by_cases hq : Q g <;> simp [restrictedLaw,hp,hq]

theorem restricted_average (X : Ω → ℚ) :
    sumLaw (restrictedLaw P) X = (∑ g, if P g then X g else 0) / Nat.card Ω := by
  rw [div_eq_inv_mul,mul_sum,sumLaw]
  apply sum_congr rfl
  intro g _
  by_cases h : P g <;> simp [restrictedLaw,h]

variable {A : Type*} (f : Ω → A) (d : ℕ) (hd : 0 < d)
    (balanced : ∀ Q : A → Prop, Nat.card {g // P g ∧ Q (f g)} * d =
      Nat.card {g // P g} * Nat.card {v // Q v})

include hd balanced in
theorem restricted_factor (Q : A → Prop) :
    (restrictedLaw P).mass (fun g => Q (f g)) =
      ((Nat.card {v // Q v} : ℚ) / d) * total (restrictedLaw P) := by
  rw [restricted_mass,restricted_total,← mul_div_assoc,div_mul_eq_mul_div,
    mul_comm (Nat.card {v // Q v} : ℚ)]
  apply congrArg (· / (Nat.card Ω : ℚ))
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hd.ne')).mpr
  exact_mod_cast balanced Q

end ECPoints.Curve.Sampling.Moments

#print axioms ECPoints.Curve.Sampling.Moments.restricted_total
#print axioms ECPoints.Curve.Sampling.Moments.restricted_mass
#print axioms ECPoints.Curve.Sampling.Moments.restricted_average
#print axioms ECPoints.Curve.Sampling.Moments.restricted_factor
