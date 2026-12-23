import MRField.Pointing

/-!
# One-site exceptions in product weighted conductor samples
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

def hits (E : V → Prop) (s : Finset V) := ∃ i ∈ s, E i

theorem hit_estimate (u : Upper q w D A) (hx : 0 ≤ X) (E : V → Prop) :
    event q w D X (hits E) ≤ X * (reciprocal q w (D.filter E) * harmonic q w D) := by
  let f := fun i => if E i then (1:ℝ) else 0
  have hf (i) : 0 ≤ f i := by unfold f; split <;> simp
  have he : reciprocal q w (D.filter E) = ∑ i ∈ D, w i / q i * f i := by
    simp only [reciprocal,sum_filter,f,mul_ite,mul_zero,mul_one]
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (once u f hf) hx)
  rw [event,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show (window q D X).filter (hits E) ⊆ D.powerset from
      (filter_subset _ _).trans (filter_subset _ _)) (fun s hs _ => mul_nonneg hx <|
        mul_nonneg (share_nn u (mem_powerset.mp hs)) (sum_nonneg fun _ _ => hf _)))
  apply sum_le_sum
  intro s hs
  obtain ⟨hw,i,hi,he⟩ := mem_filter.mp hs
  obtain ⟨hd,hs⟩ := mem_window.mp hw
  have hm : 1 ≤ ∑ i ∈ s, f i := by
    apply le_trans _ (single_le_sum (fun _ _ => hf _) hi)
    simp [f,he]
  have hl : val w s = val q s * (share q w s * 1) := by
    rw [mul_one,share,mul_div_cancel₀ _ (val_pos u.one _).ne']
  exact hl.le.trans (mul_le_mul hs
    (mul_le_mul_of_nonneg_left hm (share_nn u hd)) (by simpa using share_nn u hd) hx)

end MRField.Euler
#print axioms MRField.Euler.hit_estimate
