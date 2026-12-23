import MRField.ReadingLaw
import MRField.PrimePassing
import MRField.WideProjection

/-! # A conditional strike bound when the full sample remembers the underlying prime -/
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
open Auxiliary Sampling
variable (b : FixedBase A p a l)
  (odd : 2 < p) (u : Finset I) (j : I) (x : ∀ i, X i)

variable {Z M : Type} [Fintype Z] [Fintype M] [Nonempty M]
    (place : Z → FinPlace (Arch.number F)) (d : ℕ) (ε δ : ℝ) (P : Bounds)

local notation "S" => MRField.Ambient.primal N H (R.θ x) (R.sites u x) (b.trivial N)

open MRField.Sampling.Uniform

theorem conditional_strike (hj : j ∉ u) (hl : R.live j) (ready : split_ready N R b j x)
    (law : sample_base N H R b u x place d ε) (draw : X j → Z × M) (hi : Injective draw)
    (he : ∀ y, MRField.Ambient.site F (R.place j y) = place (draw y).1)
    (hs : δ * Nat.card (Z × M) ≤ (Nat.card (X j) : ℝ))
    (err : Nat.card H.H / (p : ℝ)^d + ε ≤ δ * MRChecks.Quotas.tolerance P)
    {c : ℕ} (hc : covered N H b.π odd c) (ct : (c : ℝ) ≤ P.D)
    (prim : d + (Fintype.card b.group : ℝ) * Nat.log p (Nat.card H.H) ≤ P.M)
    (dual : (((finrank k H.H + 1 : ℕ) : ℝ) * d) ≤ P.M)
    (high : P.M + (R.board.out H + ∑ i ∈ u, (R.board.w H i : ℝ)) + P.D ≤ R.board.score H u x)
    (gap : ∀ V : Block N, V.H < H.H → P.M + R.board.score V u x ≤ (R.board.score H u x : ℝ)) :
    prob (R.board.bad H u j x) ≤ MRChecks.Quotas.tolerance P := by
  let z := R.outside H + ∑ i ∈ u, (R.charges H i : ℝ)
  have cost : (∑ v ∈ R.sites u x, (gain N H (R.θ x) v : ℝ)) + c ≤ z + P.D := by
    rw [R.total]
    exact add_le_add le_rfl ct
  have high' : P.M + (z + P.D) ≤ rnk N H (R.θ x) (R.sites u x) := by
    rw [← add_assoc]
    exact high
  obtain ⟨W,w,q,indep⟩ := supply N H b.π (b.trivial N) b.cycl odd (R.θ x) (R.sites u x)
    hc (separated N R u x) prim dual cost high' gap
  obtain ⟨sample⟩ := sample_rows N H R b odd u x place d ε law w q
  have : Finite (S).H := block_finite N H
  refine pushed_bound draw _ hi (tol_pos P).le hs
    ((Samples.bound q sample indep _ ?_).trans err)
  rintro t g hg hit read ⟨y,rfl,bad⟩
  have hhit : Surjective ((S).x (back (Arch.group F g))) := by
    rw [MulEquiv.symm_apply_apply]
    exact hit
  refine power_passes N H R b odd u j x hj hl ready w y (Arch.group F g)
    (by rw [he]; exact hg) hhit ?_ bad
  rw [MulEquiv.symm_apply_apply]
  exact read

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.conditional_strike
