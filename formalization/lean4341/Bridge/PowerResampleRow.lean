import Bridge.PowerResampleLoss

/-!
# Resampling with variable row mass

Each row retains its unconditional weight in the actual sample.
An upper envelope on this weight is sufficient. Empty original rows,
deletions and nonintegral expected row sizes are allowed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

namespace ECPoints.Resample
open Selmer.Support
open scoped Classical

variable {Ω L : Type} [Fintype Ω] [Fintype L]

def even (L : Type) [Fintype L] (a : ℚ) (_ : L) : ℚ := a / Fintype.card L

theorem even_total [Nonempty L] (a : ℚ) : (∑ z : L, even L a z) = a := by
  rw [show (∑ z : L, even L a z) = ∑ _ : L, a / (Fintype.card L : ℚ) from rfl,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem mass_le {a b : Ω → ℚ} (h : ∀ x, a x ≤ b x) (P : Ω → Prop) :
    mass a P ≤ mass b P := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : P x <;> simp [hx,h]

theorem mass_inclusion {a : Ω → ℚ} (hn : ∀ x, 0 ≤ a x)
    {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    mass a P ≤ mass a Q := by
  unfold mass
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : P x
  · rw [ite_eq_left hx,ite_eq_left (h x hx)]
  · rw [ite_eq_right hx]
    split <;> first | exact hn x | exact le_rfl

theorem even_le [Nonempty L] (a b : ℚ) (P : L → Prop) :
    mass (even L a) P ≤ mass (even L b) P + max (a-b) 0 := by
  by_cases h : a ≤ b
  · rw [max_eq_right (sub_nonpos.mpr h),add_zero]
    exact mass_le (fun _ => div_le_div_of_nonneg_right h (Nat.cast_nonneg _)) P
  · have keep : Fits (even L b) id (even L a) := by
      intro z
      have e : atoms (even L b) id z = even L b z := by simp [atoms,mass]
      rw [e]
      exact div_le_div_of_nonneg_right (le_of_not_ge h) (Nat.cast_nonneg _)
    have z := keep.bound P
    rw [even_total,even_total] at z
    rwa [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]

namespace Fibre
variable (r : Fibre L)

def total := ∑ ω, r.μ ω

theorem flat (P : L → Prop) :
    mass r.weight (P ∘ Prod.snd) = mass (even L r.total) P := by
  change mass (product L r.μ) (P ∘ Prod.snd) = _
  rw [second r.μ r.read P]
  unfold Selmer.Exposure.uniform even total
  rw [total_atoms]

def excess (b : ℚ) := max (r.total - b) 0

theorem upper [Nonempty L] (b : ℚ) (P : L → Prop) :
    mass r.μ (P ∘ r.read) ≤ mass (even L b) P + (r.excess b + r.cost) := by
  have h := (abs_le.mp (r.err P)).2
  rw [r.flat] at h
  unfold excess
  linarith only [h,even_le r.total b P]

end Fibre

theorem Fits.lower {a : Ω → ℚ} {f : Ω → L} {b : L → ℚ} (h : Fits a f b)
    (P : L → Prop) : mass a (P ∘ f) ≤ mass b P := by
  rw [regroup]
  exact mass_le h P

end ECPoints.Resample

#print axioms ECPoints.Resample.Fibre.upper
#print axioms ECPoints.Resample.Fits.lower
