import MRChecks.ScalarRows

/-! # A nonzero dual reading at a conjugate generator is nonzero on Frobenius -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Detection
open MRChecks.ScalarRows
variable {Γ D : Type} [Group Γ] [Group D] {p : ℕ} [Fact p.Prime]
  {φ : Γ →* D} (S : Space p φ)

theorem zero_unit (e : S.E) : S.x 1 e = 0 := by
  have h := S.cocycle 1 1 e
  rw [one_mul,S.fixed 1 (one_mem _)] at h
  exact add_left_cancel (show S.x 1 e + S.x 1 e = S.x 1 e + 0 from
    h.symm.trans (add_zero _).symm)

theorem zero_power {g : Γ} {e : S.E} (h : S.x g e = 0) (n : ℕ) : S.x (g^n) e = 0 := by
  induction n with
  | zero => rw [pow_zero,zero_unit]
  | succ n ih => rw [pow_succ,S.cocycle,ih,h,map_zero,zero_add]

theorem dual_power {g : Γ} (hg : g ∈ φ.ker) (σ : Γ) (n : ℕ) {e : S.E}
    (hr : S.x (σ*g^n*σ⁻¹) e ≠ 0) : S.x g⁻¹ e ≠ 0 := by
  intro h
  have h₁ := S.cocycle g g⁻¹ e
  rw [mul_inv_cancel,zero_unit,h,map_zero,add_zero] at h₁
  apply hr
  rw [conjugate S (φ.ker.pow_mem hg n),zero_power S h₁.symm,map_zero]

end MRField.Detection
#print axioms MRField.Detection.dual_power
