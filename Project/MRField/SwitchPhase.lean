import MRField.PhaseTest

/-!
# Averaging a uniform bound over arbitrary old histories
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Phase
open MRChecks MRChecks.Masked MRChecks.Sampling Finset
open scoped BigOperators Classical
variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] {δ r : ℝ}

variable {Y : Type} [Fintype Y]
    {keep : X → Prop} {label : X → ZMod p} {score : X → ℝ}

theorem UniformLabel.resample [Nonempty X] (put : X → Y → X)
    (fresh : ∀ f : X → ℝ, (𝔼 x, f x) = 𝔼 x, 𝔼 y, f (put x y))
    (old : ∀ x y, keep (put x y) ↔ keep x) (hd : 0 ≤ δ)
    (bound : ∀ x, keep x →
      UniformLabel (fun _ => True) (label ∘ put x) (score ∘ put x) δ) :
    UniformLabel keep label score δ := by
  intro f hf
  rw [fresh]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ => ?_)
  by_cases h : keep x
  · simpa only [old,h,ite_true,Function.comp_apply] using bound x h f hf
  · simp [old,h,hd]

theorem UniformLabel.congr {l : X → ZMod p} {s : X → ℝ}
    (h : UniformLabel keep label score δ)
    (hl : ∀ x, keep x → label x = l x) (hs : ∀ x, keep x → score x = s x) :
    UniformLabel keep l s δ := by
  intro f hf
  apply le_trans _ (h f hf)
  apply le_of_eq
  congr 1
  refine expect_congr rfl fun x _ => ?_
  by_cases hx : keep x
  · rw [hl x hx,hs x hx]
  simp [hx]

theorem of_law (L : Law p) (read : X → L.Ω)
    (near : ∀ f : L.Ω → ℝ, (∀ w, |f w| ≤ 1) →
      |(𝔼 x, f (read x)) - 𝔼 w, f w| ≤ δ) :
    UniformLabel (fun _ => True) (L.label ∘ read) (L.score ∘ read) (2*δ) := by
  intro f hf
  have h := near (fun w => difference L f w / 2)
    (fun w => by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
                 exact div_le_one_of_le₀ (range_difference L hf w) (by norm_num))
  rw [← expect_div,← expect_div,zero_difference,zero_div,sub_zero,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num),mul_comm] at h
  simpa only [ite_true,Function.comp_apply,difference] using h

end MRField.Phase
#print axioms MRField.Phase.UniformLabel.resample
#print axioms MRField.Phase.of_law
