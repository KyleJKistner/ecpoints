import MRField.ChoicesBound

/-! # The index, split and fixed-place inequalities needed after removing one prime -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace MRField.Sampling
open MRChecks.Quotas Ambient
open scoped Classical

structure Room (a b : ℝ) (J B : ℕ) (P : Bounds) : Prop where
  supply : 16 * P.R * a ≤ b
  short : 4 * B * a ≤ P.R * b * J

variable {a b u v w : ℝ} {J B i : ℕ} {P : Bounds}

theorem Room.plenty (r : Room a b J B P) (hi : 4 ≤ b*i)
    (h : u ≤ a*i) (h' : b/2*i ≤ v+1) : 4*P.R*u ≤ v := by
  have hr := P.rpos
  linarith [mul_le_mul_of_nonneg_right r.supply (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_left h hr.le]

theorem Room.sparse (r : Room a b J B P) (hb : 0 < b) (hi : 4 ≤ b*i)
    (h : w ≤ a*((i/J:ℕ):ℝ)) (h' : b/2*i ≤ u+1) : B*w ≤ P.R*u := by
  have hr := P.rpos
  have hd : (((i/J:ℕ):ℝ) * J) ≤ i := by exact_mod_cast Nat.div_mul_le_self i J
  have h₁ := mul_le_mul_of_nonneg_right r.short (Nat.cast_nonneg (α := ℝ) (i/J))
  have h₂ := mul_le_mul_of_nonneg_left hd (mul_pos hr hb).le
  have h₃ := mul_le_mul_of_nonneg_left (show b*i ≤ 4*u by linarith) hr.le
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) B)]

theorem Room.choose (ha : 0 < a) (hb : 0 < b) (B : ℕ) :
    ∃ R : ℝ, 0 < R ∧ 16*R*a ≤ b ∧
      ∃ J : ℕ, 0 < J ∧ 2*a ≤ b*J ∧ 4*B*a ≤ R*b*J := by
  let R := b/(16*a)
  have hr : 0 < R := by unfold R; positivity
  refine ⟨R,hr,?_,?_⟩
  · rw [mul_comm 16, mul_assoc]
    exact (div_mul_cancel₀ b (by positivity : 16*a ≠ 0)).le
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (2*a/b) (4*B*a/(R*b)))
  have h := (div_lt_iff₀' hb).mp (lt_of_le_of_lt (le_max_left _ _) hJ)
  refine ⟨J,?_,h.le,((div_lt_iff₀' (mul_pos hr hb)).mp
    (lt_of_le_of_lt (le_max_right _ _) hJ)).le⟩
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at h
  linarith

end MRField.Sampling
#print axioms MRField.Sampling.Room.choose
#print axioms MRField.Sampling.Room.sparse
