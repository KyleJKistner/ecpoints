import Selmer.PrimeAdvanceInterval

/-!
# A shrinking interval with growing ramification support

The finite cutoff calculations use rational majorants. The only base
estimates are at the two endpoints, with a lower bound on the increment
of the main term. We allow up to 2T² exposed conductor primes plus a
fixed set, and a fixed number of marks over each rational prime.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PrimeWindow
open Fintype Selection.Model Repeats Rates
open scoped Classical

variable {H : ℚ} {T m J b d c : ℕ}

def excess (J b : ℕ) := 2 * (b+4) * J

theorem allowance {n : ℕ} (hn : n ≤ 2*T^2+b+1) :
    (↑(2 * (n+1) * J) : ℚ) ≤ loss (d+2) (c + excess J b) T := by
  unfold loss
  have h : 2 * (n+1) * J ≤ 2 ^ ((d+2) * T + (c + excess J b)) := by
    have hT : T^2 ≤ 2^(2*T) := by
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have h₁ : n+1 ≤ (b+4) * 2^(2*T) := by
      have h₂ := Nat.mul_le_mul_left (b+2) (show 1 ≤ 2^(2*T) from Nat.one_le_pow _ _ (by decide))
      rw [Nat.mul_one] at h₂
      rw [show b+4 = b+2+2 by omega, Nat.add_mul]
      omega
    calc
      _ ≤ 2 * ((b+4) * 2^(2*T)) * J := Nat.mul_le_mul_right J (Nat.mul_le_mul_left 2 h₁)
      _ = 2^(2*T) * excess J b := by unfold excess; ring
      _ ≤ 2^(2*T) * 2^(excess J b) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ ≤ _ := by
        rw [← pow_add, Nat.add_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

theorem loss_le (d c J b T : ℕ) :
    loss d c T ≤ loss (d+2) (c + excess J b) T := by
  unfold loss
  rw [Nat.add_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem loss_square {n R : ℕ} (hn : n ≤ 2*T^2+b+1)
    (hH : 1 ≤ H) (hR : (R : ℚ)^2 ≤ 2 * H) :
    ((↑((n+R)*J)) : ℚ)^2 ≤ H * loss (d+2) (c + excess J b) T ^ 2 := by
  have hh : 0 ≤ H := zero_le_one.trans hH
  have aux : ((n : ℚ) + R)^2 ≤ H * (2 * (n+1 : ℚ))^2 := by
    have h₀ := mul_le_mul_of_nonneg_right hH (sq_nonneg (n : ℚ))
    have h₁ := mul_nonneg hh (Nat.cast_nonneg (α := ℚ) n)
    linarith only [hR,h₀,h₁,sq_nonneg ((n : ℚ)-R),mul_nonneg hh (sq_nonneg (n : ℚ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (allowance (d := d) (c := c) hn) _) hh)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [mul_pow,mul_pow (2 * _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right aux (sq_nonneg _)

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- X indexes the lower population. Y includes the inactive marked
primes. Z contains all the other interval primes. -/
structure Window (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z]
    (T m d c J b : ℕ) (H : ℚ) (P : Finset ℕ) (live : Y → Prop) where
  q : Y → ℕ
  r : Z → ℕ
  fixed : Finset ℕ
  R : ℕ
  base : Base H (scale m T) (loss d c T) (card (X ⊕ Y ⊕ Z)) (card X)
  bounded : fixed.card ≤ b
  height : (R : ℚ)^2 ≤ 2 * H
  marked : ∀ p, multiplicity q p ≤ J
  other : ∀ p, multiplicity r p ≤ J
  seen : ∀ y, ¬live y → q y ∈ P
  omitted : ∀ z, r z ∈ fixed ∨ (r z)^2 ≤ R^2

namespace Window

variable {P : Finset ℕ} {live : Y → Prop}
  (A : Window X Y Z T m d c J b H P live)

include A
theorem bound (size : P.card ≤ 2*T^2) :
    ((card {y // ¬live y} : ℚ) + card Z)^2 ≤ H * loss (d+2) (c + excess J b) T ^ 2 := by
  have h := deletion A.q A.r live A.marked A.other A.seen A.omitted
  rw [show P.card + A.fixed.card + A.R + 1 = P.card + A.fixed.card + 1 + A.R by omega] at h
  have hH : 1 ≤ H := le_trans (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))) A.base.height
  rw [← Nat.cast_add]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 2).trans
    (loss_square ?_ hH A.height)
  exact Nat.add_le_add_right (Nat.add_le_add size A.bounded) 1

theorem interval (size : P.card ≤ 2*T^2) (large : 4 * loss d c T ≤ scale m T) :
    ∃ I : Interval, I.hi = card (X ⊕ Y ⊕ Z) ∧ I.lo = card X ∧
      I.upper = H / scale m T ∧ I.lower = H / scale m T ∧
      (card {y // ¬live y} : ℚ) + card Z ≤ I.loss ∧
      Increments I H (scale m T) (loss (d+2) (c + excess J b) T) := by
  have hL : 1 ≤ loss d c T := one_le_pow₀ (by norm_num)
  have grows := (A.base.grows hL large).2
  have hS := scale_pos m T
  have hR : H / scale m T * scale m T ≤ H := (div_mul_cancel₀ _ hS.ne').le
  refine ⟨⟨_,_,_,_,_,grows⟩,rfl,rfl,rfl,rfl,le_rfl,⟨⟨A.base.height,?_⟩,
    hR,hR,A.bound size⟩⟩
  obtain ⟨u,v,gap,hi,lo⟩ := A.base.main
  have hH := le_trans (by positivity : (0:ℚ) ≤ scale m T ^ 4) A.base.height
  have h := nonneg_of_mul_nonneg_left (hH.trans gap) (loss_pos d c T)
  exact ⟨u,v,gap.trans (mul_le_mul_of_nonneg_left (loss_le _ _ _ _ _) h),hi,lo⟩

end Window
end Selmer.PrimeWindow
#print axioms Selmer.PrimeWindow.allowance
#print axioms Selmer.PrimeWindow.loss_square
#print axioms Selmer.PrimeWindow.Window.interval
