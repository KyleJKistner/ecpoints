import MRField.Cheb

/-!
# Truncating a finite Euler product at bounded relative cost
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Euler
open Finset Real
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {X : ℝ}

variable {A H Z R M : ℝ}

def slope (A : ℝ) := 4 * A / log 2

namespace Upper
variable (u : Upper q w D A)
include u

theorem truncation (hz : 2 ≤ Z) (hD : ∀ v ∈ D, q v ≤ Z) (hh : 1 < H)
    (hs : 2 * slope A * log Z ≤ log H) :
    harmonic q w D ≤ 2 * ∑ t ∈ window q D H, val w t / val q t := by
  let f := fun t : Finset V => val w t / val q t
  have s : window q D H ⊆ D.powerset := filter_subset _ _
  have h₁ : (harmonic q w D - ∑ t ∈ window q D H, f t) * log H ≤
      ∑ t ∈ D.powerset, f t * log (val q t) := by
    rw [expand,← sum_sdiff_eq_sub s,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show D.powerset \ window q D H ⊆ D.powerset from sdiff_subset) ?_)
    · apply sum_le_sum
      intro t ht
      obtain ⟨hT,he⟩ := mem_sdiff.mp ht
      have hsub := mem_powerset.mp hT
      have hl : H ≤ val q t := le_of_not_ge fun h => he (mem_window.mpr ⟨hsub,h⟩)
      exact mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans hh) hl)
        (div_nonneg (val_nonneg fun v hv => u.nonneg v (hsub hv)) (val_pos u.one _).le)
    intro t ht _
    exact mul_nonneg (div_nonneg (val_nonneg fun v hv =>
      u.nonneg v (mem_powerset.mp ht hv)) (val_pos u.one _).le) (log_nonneg (val_one u.one _))
  have h₂ := h₁.trans (derivative_bound u.one u.nonneg)
  have h₃ : 2 * logDerivative q w D ≤ log H := by
    unfold slope at hs
    linarith [u.derivative hz hD]
  apply le_of_mul_le_mul_right _ (log_pos hh)
  unfold f at h₂
  linarith [mul_le_mul_of_nonneg_left h₃ u.harm_pos.le]

theorem tail_estimate (hz : 1 < Z) (hr : 2 ≤ R) (hD : ∀ v ∈ D, q v ≤ R)
    (hs : slope A * log R ≤ M * log Z) :
    harmonic q w D ≤ exp M * harmonic q w (below q D Z) := by
  let E := below q D Z
  let T := D \ E
  have hE : E ⊆ D := filter_subset _ _
  have hs' : T ⊆ D := sdiff_subset
  have hl : log Z * log (harmonic q w T) ≤ logDerivative q w D := by
    unfold harmonic
    rw [log_prod fun v hv => (by
      have := div_nonneg (u.nonneg v (hs' hv)) (u.positive v).le
      linarith : 1 + w v / q v ≠ 0),mul_sum,logDerivative]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs' (fun v hv _ =>
      div_nonneg (atom_nonneg u.one (u.nonneg v hv)) (u.positive v).le))
    apply sum_le_sum
    intro v hv
    have hp := div_nonneg (u.nonneg v (hs' hv)) (u.positive v).le
    have ht : Z ≤ q v := le_of_not_ge fun h =>
      (mem_sdiff.mp hv).2 (mem_below.mpr ⟨hs' hv,h⟩)
    have hx : log (1 + w v / q v) ≤ w v / q v := by
      linarith [log_le_sub_one_of_pos (show 0 < 1 + w v / q v by linarith)]
    exact (mul_le_mul_of_nonneg_left hx (log_pos hz).le).trans
      ((mul_le_mul_of_nonneg_right (log_le_log (zero_lt_one.trans hz) ht) hp).trans_eq (by ring))
  have hu : log (harmonic q w T) ≤ M := by
    apply le_of_mul_le_mul_left _ (log_pos hz)
    exact hl.trans ((u.derivative hr hD).trans (hs.trans_eq (mul_comm _ _)))
  have hprod : harmonic q w D = harmonic q w T * harmonic q w E :=
    (prod_sdiff hE).symm
  rw [hprod]
  apply mul_le_mul_of_nonneg_right _ (u.sub hE).harm_pos.le
  simpa only [exp_log (u.sub hs').harm_pos] using exp_le_exp.mpr hu

end Upper
end MRField.Euler
