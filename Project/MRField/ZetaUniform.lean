import MRField.ZetaSmoothed

/-!
# A uniform effective Chebyshev estimate on totally complex fields
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.ZetaPrime
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
open NumberField Filter
open scoped Topology
variable (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]

open Real

theorem local_difference {B c t u : ℝ} (hB : 0 < B)
    (hc : ∀ t : ℝ, 0 ≤ t → |err K t - c| ≤ B * scale K * exp (-t/2) * (1+t))
    (ht : 1 ≤ t) (hu : |u| ≤ 1) :
    |err K (t+u) - err K t| ≤
      (2 * exp 1 + 1) * B * scale K * exp (-t/2) * (1+t) := by
  have hsc := scale_pos K
  have h₀ : 0 ≤ t := by linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  calc
    _ ≤ |err K (t+u) - c| + |err K t - c| := abs_sub_le _ _ _ |>.trans_eq (by rw [abs_sub_comm c])
    _ ≤ B * scale K * exp (-(t+u)/2) * (1+(t+u)) + B * scale K * exp (-t/2) * (1+t) :=
        add_le_add (hc _ (by linarith)) (hc _ h₀)
    _ ≤ B * scale K * exp (1+ -t/2) * (2*(1+t)) + B * scale K * exp (-t/2) * (1+t) := by
      gcongr <;> linarith
    _ = _ := by rw [exp_add]; ring

theorem remove_smoothing {B c : ℝ} (hB : 0 < B)
    (hc : ∀ t : ℝ, 0 ≤ t → |err K t - c| ≤ B * scale K * exp (-t/2) * (1+t))
    {t : ℝ} (ht : 1 ≤ t) :
    |exp (-t) * psi K t - 1| ≤
      (1 + 4 * (2 * exp 1 + 1) * B) * scale K * exp (-t/4) * (1+t) := by
  let h := exp (-t/4) / 2
  have hp : 0 < h := by unfold h; positivity
  have hs : h ≤ 1/2 := by
    have := exp_le_one_iff.mpr (show -t/4 ≤ 0 from by linarith)
    unfold h
    linarith
  have hu {u} (ha : |u| ≤ 1) := local_difference K hB hc ht ha
  have he := quotient K hp hs (hu (u := h) (abs_le.mpr ⟨by linarith, by linarith⟩))
    (hu (u := -h) (abs_le.mpr ⟨by linarith, by linarith⟩))
  rw [show -t / 2 = -t / 4 + -t / 4 by ring,exp_add] at he
  have hh : 1 ≤ scale K * (1+t) :=
    one_le_mul_of_one_le_of_one_le (scale_bounds K).1 (by linarith)
  apply le_of_mul_le_mul_right (he.trans _) hp
  unfold h
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (exp (-t/4)))]

theorem uniform_psi :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Type) [Field L] [NumberField L] [NumberField.IsTotallyComplex L],
      OnLine L → ∀ t : ℝ, 1 ≤ t →
        |exp (-t) * psi L t - 1| ≤ C * scale L * exp (-t/4) * (1+t) := by
  obtain ⟨B,hB,h⟩ := uniform_error
  refine ⟨1 + 4 * (2 * exp 1 + 1) * B, by positivity, fun L _ _ _ hL t ht => ?_⟩
  obtain ⟨c,hc⟩ := h L hL
  exact remove_smoothing L hB hc ht

end MRField.ZetaPrime
#print axioms MRField.ZetaPrime.uniform_psi
