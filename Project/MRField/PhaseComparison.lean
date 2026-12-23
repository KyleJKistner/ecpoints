import MRField.PhaseTrial
import MRField.SwitchPhase

/-!
# The finite comparison for the actual doubled experiment

On retained histories only the distinguished option is resampled.
All other coordinates, including any extra indices in the cylinder,
are fixed in this operation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Phase
open Finset Function MRChecks MRChecks.Box
open MRField.Sampling.Uniform MRField.Sites
open scoped BigOperators Classical
variable {I : Type} [DecidableEq I] [Fintype I]
  {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {M : ℕ}

open Arrays MRChecks.Tags MRChecks.Relabel
variable {x u : Vertex I} {S : Finset (Tag I)}

variable {p : ℕ} [Fact p.Prime]
namespace Mesh
variable (D : Mesh x u M) (J : Finset I) (A : Matrix X M → Prop)
    (label : Matrix X M → ZMod p) (mask : I → Matrix X M → Prop)

variable {D J A label mask}
namespace Data
variable (H : D.Data J A label mask) {r δ : ℝ}
    {keep missed bad : Matrix X M → Prop}

omit [∀ i, Nonempty (X i)] in
theorem lost (hm : ∀ w, (∀ K ∈ J.powerset, A (D.duplicate w K)) → ¬keep w → missed w ∨ bad w)
    (hr : prob missed ≤ r) (hd : prob bad ≤ δ) :
    (𝔼 w, |if keep w then 0 else D.score J A label w|) ≤ r + δ := by
  apply le_trans _ (add_le_add hr hd)
  unfold prob
  rw [← expect_add_distrib]
  refine expect_le_expect fun w _ => ?_
  by_cases k : keep w
  · rw [ite_eq_left k,abs_zero]
    split_ifs <;> norm_num
  rw [ite_eq_right k]
  by_cases hs : D.score J A label w = 0
  · rw [hs,abs_zero]; split_ifs <;> norm_num
  apply le_trans (D.small J A label w)
  rcases hm w (D.supports J A label w hs) k with h|h <;> simp [h] <;> split <;> norm_num

include H in
theorem compare (z : I)
    (old : ∀ w y, keep (replace z (D.slot z) w y) ↔ keep w)
    (hd : 0 ≤ δ)
    (fresh : ∀ w, keep w →
      UniformLabel (fun _ => True) (label ∘ replace z (D.slot z) w)
        (D.score J A label ∘ replace z (D.slot z) w) δ)
    (hm : ∀ w, (∀ K ∈ J.powerset, A (D.duplicate w K)) → ¬keep w → missed w ∨ bad w)
    (hr : prob missed ≤ r) (hb : prob bad ≤ δ) :
    Approximation.FiniteTest p J.card
      (prob (fun w => passed A mask J w ∧ label w = 0) - prob (passed A mask J) * (1/(p:ℝ))) r δ := by
  have hu := UniformLabel.resample (label := label) (score := D.score J A label)
    _ (renew z (D.slot z)) old hd fresh
  have h := finiteTest H.trial keep (D.small J A label) hu
    (lost (label := label) hm hr hb)
  rwa [H.length,H.correlation] at h

end Data
end Mesh
end MRField.Phase
#print axioms MRField.Phase.Mesh.Data.compare
