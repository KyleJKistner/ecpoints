import MRField.Bands
import MRField.Tilt

/-!
# A bound for an event by a marked prime count

The normalizing harmonic factor is the same for both signs of t.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

variable {B : Finset V} (u : Upper q w D A)
include u

theorem mean_hi (hb : B ⊆ D) : mean q w B ≤ reciprocal q w B := by
  apply sum_le_sum
  intro v hv
  have hw := u.nonneg _ (hb hv)
  exact div_le_div_of_nonneg_left hw (u.positive v) (le_add_of_nonneg_right hw)

theorem mean_lo (hb : B ⊆ D) {M : ℝ} (hm : 0 ≤ M) (hw : ∀ v ∈ B, w v ≤ M) :
    reciprocal q w B ≤ (1+M)*mean q w B := by
  rw [mean,mul_sum]
  apply sum_le_sum
  intro v hv
  have hz := u.positive v
  have hn := u.nonneg _ (hb hv)
  have hh := (hw v hv).trans (le_mul_of_one_le_right hm (u.one v))
  rw [chance,← mul_div_assoc,div_le_div_iff₀ hz (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh hn]

theorem event_nn (X : ℝ) (P : Finset V → Prop) : 0 ≤ event q w D X P :=
  sum_nonneg fun _ hs => val_nonneg fun _ hv =>
    u.nonneg _ ((mem_window.mp (mem_filter.mp hs).1).1 hv)

theorem event_mono {P Q : Finset V → Prop} (he : ∀ s ∈ window q D X, P s → Q s) :
    event q w D X P ≤ event q w D X Q := by
  refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun s hs _ => ?_)
  · obtain ⟨hs,hp⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs,he s hs hp⟩
  exact val_nonneg fun v hv => u.nonneg _ ((mem_window.mp (mem_filter.mp hs).1).1 hv)

theorem event_union (X : ℝ) (P Q : Finset V → Prop) :
    event q w D X (fun s => P s ∨ Q s) ≤ event q w D X P + event q w D X Q := by
  simp only [event,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  have hw := val_nonneg fun v hv => u.nonneg _ ((mem_window.mp hs).1 hv)
  by_cases p : P s <;> by_cases z : Q s <;> simp [p,z,hw]

theorem event_shift (B : Finset V) (t r : ℝ) {P : Finset V → Prop}
    (he : ∀ s ∈ window q D X, P s → r ≤ t * count B s) :
    event q w D X P ≤ exp (-r) * mass q (tilt w B t) D X := by
  rw [event,mass,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset P _)
    (fun s hs _ => mul_nonneg (exp_pos _).le (val_nonneg (fun _ hv =>
      (upper_change u B t).nonneg _ ((mem_window.mp hs).1 hv)))))
  apply sum_le_sum
  intro s hs
  obtain ⟨hs,hp⟩ := mem_filter.mp hs
  rw [tilt_val,← mul_assoc,← exp_add]
  exact le_mul_of_one_le_left (val_nonneg fun v hv => u.nonneg _ ((mem_window.mp hs).1 hv))
    (one_le_exp_iff.mpr (by linarith [he s hs hp]))

theorem moment (hx : 1 < X) (hb : B ⊆ D) (t r : ℝ) {P : Finset V → Prop}
    (he : ∀ s ∈ window q D X, P s → r ≤ t * count B s) :
    event q w D X P * log X ≤ ((exp t + 1)*A + 1) *
      (X * harmonic q w D) * exp ((exp t - 1) * mean q w B - r) := by
  have hx' := zero_lt_one.trans hx
  have ha := u.pos
  apply (mul_le_mul_of_nonneg_right (event_shift u B t r he) (log_pos hx).le).trans
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left ((upper_change u B t).upper hx') (exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (harmonic_change u hb t) (by positivity)) (exp_pos (-r)).le).trans
  rw [sub_eq_add_neg _ r,exp_add]
  exact le_of_eq (by ring)

end MRField.Euler
#print axioms MRField.Euler.moment
