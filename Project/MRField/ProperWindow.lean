import MRChecks.Windows

/-! # One unused coordinate for a closed face at either candidate order -/
noncomputable section
set_option autoImplicit false
namespace MRField
open MRChecks.Windows MRChecks.Blocks Finset

theorem strict_room {colors l M b i : ℕ} (hi : i < M) :
    (schedule colors l M b).n i + 2 < width colors l M b := by
  let a := start colors l b
  have ha : 0 < a := by unfold a start; omega
  have big : 0 < a * 16^i := by positivity
  have h := Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide : 0 < 16) hi)
  change a * 16^i + 2 < a * 16^M + 2
  rw [pow_succ,← mul_assoc] at h
  omega

theorem spare_place {k t : ℕ} (w : Order k) (fit : t < k) :
    ∃ j : Fin k, ∀ H : Finset (Fin k), ↑H ⊆ front w t → j ∉ H := by
  refine ⟨w.symm ⟨t,fit⟩,fun H sub hj => ?_⟩
  have h := sub hj
  change (w (w.symm ⟨t,fit⟩)).val < t at h
  simp at h

end MRField
#print axioms MRField.strict_room
#print axioms MRField.spare_place
