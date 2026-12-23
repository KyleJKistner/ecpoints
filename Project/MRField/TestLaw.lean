import MRField.TestField
import MRField.NearFibre

/-! # The bad proportion for a marked prime with fixed initial image -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Detection
open MRChecks MRChecks.ScalarRows MRChecks.EvaluationLists Module LinearMap
open scoped Classical
variable {G D I : Type} [Group G] [Group D] {p d : ℕ} [hp : Fact p.Prime]
    {φ : G →* D} {S Y : Space p φ} (χ : I → Functional S)
    (q : Lists (I := I) S Y d) (σ : G)
open Finset
open scoped BigOperators
namespace Packet

variable [Fintype I] (R : Set D)
local notation "Q" => quotient χ q R
local notation "X" => FrobRecord.RowsOf χ q Q
local notation "F" => FrobRecord.F χ q Q

def chance [Fintype X] (g : X) : ℝ :=
  if g ∈ Localize.failures F then 1 else 0

theorem fraction [Fintype X] [Nonempty X]
    (hi : ∀ j, independent (value χ q j) φ) :
    (𝔼 g, chance χ q R g) ≤ Fintype.card (Option I) / (p:ℝ)^d := by
  rw [Fintype.expect_eq_sum_div_card]
  have h := score χ q R hi
  simp only [chance,← Finset.sum_filter,Finset.sum_const,Finset.filter_mem_eq_inter,
    Finset.univ_inter, nsmul_eq_mul, mul_one] 
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one_div] using h

def Close {Ω T : Type} [Fintype Ω] [Fintype T] (z : Ω → T) (δ : ℝ) :=
  ∀ f : T → ℝ, (∀ g, 0 ≤ f g ∧ f g ≤ 1) → |(𝔼 u, f (z u)) - 𝔼 g, f g| ≤ δ

theorem conditional {A B : Type} [Fintype A] [Fintype B] {P : A → Prop}
    {J : B → Prop} [DecidablePred J] [DecidablePred P] [Nonempty {a // P a}]
    {z : A → B} {d : {a // P a} → {b // J b}} {δ : ℝ}
    (h : Sites.Near z δ) (hp : ∀ u, P u ↔ J (z u))
    (he : ∀ u, (d u).val = z u.val) : Close d δ :=
  h.on_fibre hp he

theorem loss {Ω : Type} [Fintype Ω] [Nonempty Ω] [Fintype X] {δ : ℝ}
    (z : Ω → X) (near : Close z δ) (hi : ∀ j, independent (value χ q j) φ) :
    (𝔼 u, chance χ q R (z u)) ≤ Fintype.card (Option I) / (p:ℝ)^d + δ := by
  have : Nonempty X := Nonempty.map z inferInstance
  have h := near (chance χ q R) (fun g => by unfold chance; split <;> simp)
  exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)).trans
    (add_le_add (fraction χ q R hi) le_rfl)

end Packet
end MRField.Detection
#print axioms MRField.Detection.Packet.loss
