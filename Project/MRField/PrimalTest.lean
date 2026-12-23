import MRField.TestLaw

/-! # Discarding auxiliary markings after the localization tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Detection
open MRChecks MRChecks.ScalarRows MRChecks.EvaluationLists Module LinearMap
open scoped Classical
variable {G D I : Type} [Group G] [Group D] {p d : ℕ} [hp : Fact p.Prime]
    {φ : G →* D} {S Y : Space p φ} (χ : I → Functional S)
    (q : Lists (I := I) S Y d) (σ : G)

namespace Packet
open Finset Sites
open scoped BigOperators
variable [Fintype I] (R : Set D)
local notation "Q" => quotient χ q R
local notation "X" => FrobRecord.RowsOf χ q Q
local notation "F" => FrobRecord.F χ q Q

theorem exceptional {Ω W : Type} [Fintype Ω] [Nonempty Ω] [Fintype W]
    [Fintype X] (z : Ω → X) {δ c : ℝ} (h : Close z δ)
    {π : Ω → W} (he : EqualMass π c)
    (hi : ∀ j, independent (value χ q j) φ)
    (all : complete χ) (s : Ω → G)
    (hr : ∀ u, (z u).val = down q (s u))
    (bad : W → Prop) [DecidablePred bad]
    (hg : ∀ u, Function.Surjective (S.x (s u)) →
      (∃ e, Y.x (s u) e ≠ 0) → ¬ bad (π u)) :
    (𝔼 w : W, if bad w then (1:ℝ) else 0) ≤
      Fintype.card (Option I) / (p:ℝ)^d + δ := by
  rw [← he.expect (fun w => if bad w then (1:ℝ) else 0)]
  apply le_trans _ (loss χ q R z h hi)
  apply Finset.expect_le_expect
  intro u _
  by_cases hy : z u ∈ Localize.failures F
  · simp only [chance,ite_eq_left hy]
    split <;> norm_num
  have hi := pass χ q (s u) R all (hr u) hy
  rw [ite_eq_right (hg u hi.1 hi.2),chance,ite_eq_right hy]

end Packet
end MRField.Detection
#print axioms MRField.Detection.Packet.exceptional
