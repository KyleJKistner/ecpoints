import MRField.Release.ScoutAmbientConstants
import MRField.RareQuota

/-!
# Positive uniform allowance for setting aside rare records

Doubling the original slot bound gives the two strict size margins.
The allowance for rare slots is chosen uniformly over the finite
family of candidates, independently of the product of choices.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
namespace MRScout.Residual.Blocks
open OAI.NumberTheory.Transcendence Arith Arith.Local
open MRField MRField.Ambient MRField.Isogeny MRField.Orbit MRField.Change
open Module Function Filter Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {A : SAV.AbVar F}
    {p a l : ℕ} [hp : Fact p.Prime] (N : Candidates A p a l)
    (H : Block N)
local notation "k" => ZMod p
local notation "B" => Arch.number F
local notation "back" => MulEquiv.symm (Arch.group F)


attribute [local instance] vector
open MRChecks.Quotas MRField.Sampling
variable {D : Type} [Fintype D]

variable (A p a l D) in
theorem wide_constants {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (c : ℕ) :
    ∃ (J d : ℕ) (δ ρ : ℝ) (P : Bounds), 0 < J ∧ 2*u ≤ v*J ∧ 0 < δ ∧ 0 < ρ ∧
      ∀ N : Candidates A p a l,
        SpaceFor u v J (budgetSize N) P ρ ∧ Choices.Large (N := N) P ∧
          Size (D := D) N d δ P c := by
  obtain ⟨J,d,δ,P,hJ,long,hδ,data⟩ :=
    constants A p a l D (mul_pos (show (0 : ℝ) < 2 by norm_num) hu) hv c
  obtain ⟨b,bound⟩ := common_maximum A p a l
  let ρ := P.R / (2 * b + 1)
  have hp' := P.rpos
  have hr : 0 < ρ := div_pos hp' (by positivity)
  have eq : ρ * (2 * b + 1) = P.R := div_mul_cancel₀ _ (by positivity)
  refine ⟨J,d,δ,ρ,P,hJ,by linarith,hδ,hr,fun N => ?_⟩
  obtain ⟨room,large,size⟩ := data N
  have hb := bound N (full N)
  unfold tally at hb
  have le : budgetSize N ≤ b := by omega
  have rt := mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) b)
  refine ⟨⟨?_,?_,?_,?_⟩,large,size⟩
  · linarith [room.supply]
  · linarith [room.short]
  · linarith
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le : (budgetSize N : ℝ) ≤ b) hr.le]

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.wide_constants
