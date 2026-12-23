import MRField.Release.ScoutAmbientSelect
import MRField.Release.ScoutAmbientRank

/-!
# Selecting the bounded reading list directly from the two rank gaps

The constant is fixed before the block, prior labels, or set of sites.
The running score can be any real upper bound for the sum of old gains.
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
variable {D : Type} [Group D] (φ : SAV.GK F →* D)
local notation "r" => MulEquiv.toMonoidHom (Arch.group F)
variable (base : TrivialOn N φ)
    (cyc : ∀ g ∈ φ.ker, ECPoints.Global.tateLine (Arch.number F) p ((Arch.group F) g) = 1)
variable (odd : 2 < p) (θ : Labels F p a) (s : Finset Marked)
    {W : Pool N H} (w : usable N H (testKernel φ) odd θ s W)

local notation "S" => MRField.Ambient.primal N H θ s base
local notation "Y" => target N H φ base cyc odd θ s w

def covered (c : ℕ) :=
  ∀ θ : Labels F p a, ∀ s : Finset Marked,
    Set.InjOn (MRField.Ambient.site F) s →
    ∃ W : Pool N H, usable N H (testKernel φ) odd θ s W ∧
      (rnk N H θ s : ℤ) - finrank k W ≤ ∑ v ∈ s, gain N H θ v + c

variable (A a l) in
theorem all_covered (lc : IsLocallyConstant φ) :
    ∃ c : ℕ, ∀ N : Candidates A p a l, ∀ H : Block N, covered N H φ odd c := by
  exact uniform_rank_gain A a l (testKernel φ) odd (open_over φ lc)

theorem supply [Fintype D] {d c : ℕ} {m z : ℝ}
    (cover : covered N H φ odd c) (distinct : Set.InjOn (MRField.Ambient.site F) s)
    (room : d + (Fintype.card D : ℝ) * Nat.log p (Nat.card H.H) ≤ m)
    (room' : (((finrank k H.H + 1 : ℕ) : ℝ) * d) ≤ m)
    (cost : (∑ v ∈ s, (gain N H θ v : ℝ)) + c ≤ z)
    (high : m + z ≤ rnk N H θ s)
    (gap : ∀ V : Block N, V.H < H.H → m + rnk N V θ s ≤ (rnk N H θ s : ℝ)) :
    ∃ (W : Pool N H) (h : usable N H (testKernel φ) odd θ s W),
      ∃ q : Lists S (target N H φ base cyc odd θ s h) d,
        ∀ j, independent (value (MRField.Detection.tests S) q j) φ := by
  obtain ⟨W,h,bound⟩ := cover θ s distinct
  have estimate' : (rnk N H θ s : ℝ) - finrank k W ≤
      (∑ v ∈ s, (gain N H θ v : ℝ)) + c := by exact_mod_cast bound
  have large : m ≤ (finrank k W : ℝ) := by linarith
  exact ⟨W,h,select N H φ base cyc odd θ s h room room' gap large⟩

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.covered
#print axioms MRScout.Residual.Blocks.all_covered
#print axioms MRScout.Residual.Blocks.supply
