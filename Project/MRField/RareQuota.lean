import MRField.QuotaRoom

/-! # Keeping enough room to fix all coordinates with scarce records -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace MRField.Sampling
open MRChecks.Quotas Ambient
open scoped Classical

structure SpaceFor (a b : ℝ) (J B : ℕ) (P : Bounds) (ρ : ℝ) : Prop where
  supply : 32 * P.R * a ≤ b
  short : 8 * B * a ≤ P.R * b * J
  rate : ρ ≤ P.R
  cheap : 2 * B * ρ ≤ P.R

variable {a b u v w ρ f g : ℝ} {J B i : ℕ} {P : Bounds}

theorem SpaceFor.plenty (r : SpaceFor a b J B P ρ) (hi : 4 ≤ b*i) (hu : 0 ≤ u)
    (h : u ≤ a*i) (h' : b/2*i ≤ v+1) (h₁ : v ≤ w + f) (h₂ : f ≤ ρ*u) :
    4*P.R*u ≤ w := by
  have hr := P.rpos
  linarith [mul_le_mul_of_nonneg_right r.supply (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_left h hr.le,mul_le_mul_of_nonneg_right r.rate hu,mul_nonneg hr.le hu]

theorem SpaceFor.sparse (r : SpaceFor a b J B P ρ) (hb : 0 < b) (hi : 4 ≤ b*i)
    (hu : 0 ≤ u) (h : w ≤ a*((i/J:ℕ):ℝ)) (h' : b/2*i ≤ u+1)
    (h₁ : g ≤ w + f) (h₂ : f ≤ ρ*u) : B*g ≤ P.R*u := by
  have hr := P.rpos
  have hd : (((i/J:ℕ):ℝ) * J) ≤ i := by exact_mod_cast Nat.div_mul_le_self i J
  have h₃ := mul_le_mul_of_nonneg_right r.short (Nat.cast_nonneg (α := ℝ) (i/J))
  have h₄ := mul_le_mul_of_nonneg_left hd (mul_pos hr hb).le
  have h₅ := mul_le_mul_of_nonneg_left (show b*i ≤ 4*u by linarith) hr.le
  have h₆ := mul_le_mul_of_nonneg_right r.cheap hu
  linarith [mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h h₂)) (Nat.cast_nonneg (α := ℝ) B)]

end MRField.Sampling
#print axioms MRField.Sampling.SpaceFor.plenty
#print axioms MRField.Sampling.SpaceFor.sparse
