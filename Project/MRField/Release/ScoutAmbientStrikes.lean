import MRField.Release.ScoutAmbientChoices
import MRField.Release.ScoutAmbientSample
import MRField.Release.ScoutAmbientSupply
import MRField.ChoicesBound

/-!
# From a distribution of prime records to the host's strikes condition

The dual space and the tests are chosen by the proof. The sampling
hypothesis only needs the finite record of an independent list.
All error terms and sizes are explicit.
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
open MRChecks MRChecks.ScalarRows MRChecks.EvaluationLists MRField.Detection
open MRChecks.Quotas Finset
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (R : Choices N X)
variable {D : Type} [Group D] (φ : SAV.GK F →* D)
    (base : TrivialOn N φ)
    (cyc : ∀ g ∈ φ.ker, ECPoints.Global.tateLine (Arch.number F) p ((Arch.group F) g) = 1)
    (odd : 2 < p) (d : ℕ) (δ : ℝ)

def distributed : Prop :=
  ∀ H : Block N, ∀ u : Finset I, ∀ j : I, j ∉ u → R.live j → ∀ x : ∀ i, X i,
    ∀ (W : Pool N H) (w : usable N H (testKernel φ) odd (R.θ x) (R.sites u x) W),
    let S := MRField.Ambient.primal N H (R.θ x) (R.sites u x) base
    let Y := target N H φ base cyc odd (R.θ x) (R.sites u x) w
    ∀ q : Lists (I := MRField.Detection.indices S) S Y d,
      (∀ i, independent (value (MRField.Detection.tests S) q i) φ) →
      Nonempty (Samples.Sample q δ (realizes N R j x))

variable [Fintype D] (P : Bounds)

structure Size (c : ℕ) : Prop where
  total : (c : ℝ) ≤ P.D
  first : ∀ H : Block N, d + (Fintype.card D : ℝ) * Nat.log p (Nat.card H.H) ≤ P.M
  second : ∀ H : Block N, (((finrank k H.H + 1 : ℕ) : ℝ) * d) ≤ P.M
  error : ∀ H : Block N, Nat.card H.H / (p : ℝ)^d + δ ≤ MRChecks.Quotas.tolerance P

theorem strikes {c : ℕ} (hc : ∀ H : Block N, covered N H φ odd c)
    (size : Size (D := D) N d δ P c)
    (draw : distributed N R φ base cyc odd d δ) :
    R.board.Strikes P := by
  intro H u j hj live x high gap
  let z := R.outside H + ∑ i ∈ u, (R.charges H i : ℝ)
  have cost : (∑ v ∈ R.sites u x, (gain N H (R.θ x) v : ℝ)) + c ≤ z + P.D := by
    rw [R.total]
    exact add_le_add le_rfl size.total
  have high' : P.M + (z + P.D) ≤ rnk N H (R.θ x) (R.sites u x) := by
    rw [← add_assoc]
    exact high
  obtain ⟨W,w,q,indep⟩ := supply N H φ base cyc odd (R.θ x) (R.sites u x)
    (hc H) (separated N R u x) (size.first H) (size.second H) cost high' gap
  obtain ⟨sample⟩ := draw H u j hj live x W w q indep
  have : Finite (MRField.Ambient.primal N H (R.θ x) (R.sites u x) base).H := block_finite N H
  refine (Samples.bound q sample indep (R.board.bad H u j x) ?_).trans (size.error H)
  intro y g data hit read
  exact not_not.mpr (successful N H φ base cyc odd (R.θ x) (R.sites u x) w
    (R.θ (update x j y)) (R.place j y) (R.previous u j hj x y)
    (new_choice N R u j x hj live y g data) hit read)

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.distributed
#print axioms MRScout.Residual.Blocks.Size
#print axioms MRScout.Residual.Blocks.strikes
