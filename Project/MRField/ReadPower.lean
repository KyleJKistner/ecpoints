import MRField.Release.ScoutAmbientChoices
import MRField.ConjugateEvaluation
import MRField.DualPower

/-! # Using conjugates of Frobenius powers in the two rank tests -/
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

variable (η : Labels F p a) (v : Marked)
local notation "G" => localGal B (Sigma.snd v)
local notation "π₁" => resK B (Sigma.snd v)


theorem successful_power (he : same s η θ) {flag : Bool} {g : SAV.GK F}
    (place : geometric N s η v flag g⁻¹) (fixed_by : flag = true → g ∈ φ.ker)
    (τ : SAV.GK F) (n : ℕ)
    (hit : Surjective ((S).x (τ*g^n*τ⁻¹))) (read : ∃ e, (Y).x (τ*g^n*τ⁻¹) e ≠ 0) :
    Nat.card H.H ≤ Nat.card (seen F v (space N H θ s)) ∧
      (flag = true → misses N H η s v) := by
  constructor
  · have hg : g ∈ region v.2 F := (region v.2 F).inv_mem_iff.mp place.1
    exact observed_conjugate N H θ s base v (g^n) τ ((region v.2 F).pow_mem hg n) hit
  intro enabled
  obtain ⟨fixed,fresh,uniq,hv,cycl,σ,fr,hg,i,hi,label⟩ := place.2 enabled
  obtain ⟨y,hy⟩ := read
  have key := dual_power Y (fixed_by enabled) τ n hy
  have nonzero : y.val (π₁ σ⁻¹) ≠ 0 := by
    change y.val (Arch.group F g⁻¹) ≠ 0 at key
    rw [hg, MulEquiv.apply_symm_apply] at key
    exact key
  exact strict_image N H (testKernel φ) odd η s v fixed
    (change_labels N H φ odd θ s w η he) fresh uniq hv cycl fr y.prop nonzero i hi label

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.successful_power
