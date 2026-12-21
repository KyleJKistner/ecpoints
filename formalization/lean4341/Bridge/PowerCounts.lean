import Bridge.PowerDrift
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Counting with finite samples in the residual rank argument

All conditional frequencies are rational. Empty branches get frequency
zero and impose no extra nonemptiness requirements.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Drift
open Selmer.Drift
open scoped Classical

variable {Ω : Type*} (s t : Finset Ω)

def mass (s : Finset Ω) : ℚ := s.card

theorem mass_nonneg : 0 ≤ mass s := Nat.cast_nonneg _

theorem mass_union (h : Disjoint s t) :
    mass (s.disjUnion t h) = mass s + mass t := by
  simp only [mass, Finset.card_disjUnion, Nat.cast_add]

def rate (s : Finset Ω) (P : Ω → Prop) : ℚ := mass (s.filter P) / mass s

def share (s t : Finset Ω) : ℚ := mass s / (mass s + mass t)

theorem share_bounds : 0 ≤ share s t ∧ share s t ≤ 1 :=
  ⟨div_nonneg (mass_nonneg s) (add_nonneg (mass_nonneg s) (mass_nonneg t)),
    div_le_one_of_le₀ (le_add_of_nonneg_right (mass_nonneg t))
      (add_nonneg (mass_nonneg s) (mass_nonneg t))⟩

theorem mass_zero : mass s = 0 ↔ s = ∅ := by simp [mass]

theorem rate_empty (P : Ω → Prop) : rate ∅ P = 0 := by simp [rate, mass]

theorem mass_rate (P : Ω → Prop) : mass s * rate s P = mass (s.filter P) := by
  by_cases h : mass s = 0
  · rw [(mass_zero s).mp h]
    simp [mass]
  unfold rate
  field_simp

theorem rate_union (h : Disjoint s t) (P : Ω → Prop) :
    rate (s.disjUnion t h) P =
      share s t * rate s P + (1 - share s t) * rate t P := by
  have hsum : mass s + mass t ≠ 0 ∨ s = ∅ ∧ t = ∅ := by
    by_cases hz : mass s + mass t = 0
    · exact Or.inr ⟨(mass_zero s).mp (by linarith [mass_nonneg s, mass_nonneg t]),
        (mass_zero t).mp (by linarith [mass_nonneg s, mass_nonneg t])⟩
    exact Or.inl hz
  rcases hsum with hs | ⟨rfl,rfl⟩
  · unfold rate at *
    conv_lhs => rw [Finset.filter_disjUnion, mass_union, mass_union, ← mass_rate s P, ← mass_rate t P]
    unfold share
    rw [div_eq_iff hs]
    have h₀ : mass s / (mass s + mass t) * (mass s + mass t) = mass s := div_mul_cancel₀ _ hs
    change mass s * rate s P + mass t * rate t P =
      (mass s / (mass s + mass t) * rate s P +
      (1 - mass s / (mass s + mass t)) * rate t P) * (mass s + mass t)
    linear_combination (rate t P - rate s P) * h₀
  · simp [rate, mass]

end ECPoints.Drift

#print axioms ECPoints.Drift.rate_union
