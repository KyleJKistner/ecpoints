import MRField.IntervalLaw

/-!
# Normalizing a finite prime sample by its actual size
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Frobenius
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Prime.PIT Local IntermediateField Finset
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : Nat.Primes} {G : Type} [Group G]

variable {M : IntermediateField ℚ ℂ} [NumberField M] {q : GK K →* G}
open Real NumberField OAI.NumberTheory.RankCircuits.PNT ZetaPrime

open CyclicTests
variable [Fintype G] {R : Finset Nat.Primes} {n : ℕ} [NeZero n] {C t u : ℝ}

theorem compare_ratios {V W X Y A B ε : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hb : 0 < B) (ha : 0 ≤ A) (hab : A ≤ B) (he : 0 ≤ ε) (hc : ε ≤ 1/2)
    (h₁ : |X*V - Y*A| ≤ ε*(Y*B)) (h₂ : |X*W - Y*B| ≤ ε*(Y*B)) :
    Y*B/2 ≤ X*W ∧ 0 < W ∧ |V/W - A/B| ≤ 4*ε := by
  have h₃ : Y*B/2 ≤ X*W := by
    linarith [mul_le_mul_of_nonneg_right hc (mul_pos hy hb).le, (abs_le.mp h₂).1]
  have hw := pos_of_mul_pos_right (lt_of_lt_of_le (half_pos (mul_pos hy hb)) h₃) hx.le
  refine ⟨h₃,hw,?_⟩
  rw [div_sub_div _ _ hw.ne' hb.ne',abs_div,abs_of_pos (mul_pos hw hb),div_le_iff₀ (mul_pos hw hb)]
  apply le_of_mul_le_mul_left _ hx
  calc
    X * |V * B - W * A| = |(X*V - Y*A)*B - (X*W - Y*B)*A| := by
      rw [show (X*V-Y*A)*B - (X*W-Y*B)*A = X*(V*B-W*A) by ring,abs_mul,abs_of_pos hx]
    _ ≤ |(X*V - Y*A)*B| + |(X*W - Y*B)*A| := abs_sub _ _
    _ ≤ ε*(Y*B)*B + ε*(Y*B)*B := by
      rw [abs_mul,abs_mul,abs_of_pos hb,abs_of_nonneg ha]
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ hb.le)
        (mul_le_mul h₂ hab ha (by positivity))
    _ ≤ X * (4*ε*(W*B)) := by
      linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ ε*B by positivity)]

def envelope (G : Type) [Fintype G] (n : ℕ) (M : Type) [Field M] [NumberField M]
    (R : Finset Nat.Primes) (C : ℝ) :=
  (1+(Fintype.card G:ℝ))^n * Fintype.card G * (C + primeCost R) * scale M

theorem small_remainder (G : Type) [Group G] [Fintype G] (n : ℕ)
    (M : Type) [Field M] [NumberField M] (R : Finset Nat.Primes)
    {Y δ : ℝ} (hd : 0 < δ)
    (h : 4 * envelope G n M R C * exp (-log Y/8) ≤ δ^2) :
    remainder G n M R C Y δ ≤ (2*δ)*Fintype.card G := by
  have h' := (div_le_iff₀ hd).mpr (by rw [← sq]; exact h :
    4 * envelope G n M R C * exp (-log Y/8) ≤ δ*δ)
  have he : multiplier G n M R C = envelope G n M R C * Fintype.card G := by
    unfold multiplier loss envelope
    ring
  rw [remainder,he]
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) (Fintype.card G))]

end MRField.Frobenius
