import MRField.Release.ScoutAmbientDrift
import MRField.Release.ScoutScalarBudget
import MRField.BlockRows

/-!
# The scalar row tests on the actual primal and dual spaces

Pull back the open subgroup on which the dual witnesses are
detected along the fixed change of algebraic closure.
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

abbrev testKernel := φ.ker.comap (Arch.group F).symm.toMonoidHom

theorem open_over (lc : IsLocallyConstant φ) : IsOpen (testKernel φ : Set (GK B)) :=
  (lc.comp_continuous (Arch.continuous_back F)) {1}

include base in
theorem fixed_action (g : SAV.GK F) (hg : g ∈ φ.ker) :
    representation N H (r g) = 1 := by
  refine LinearEquiv.ext (fun x => Subtype.ext ?_)
  change (neutral N).action.act (back (Arch.group F g)) x.val = x.val
  rw [MulEquiv.symm_apply_apply]
  exact base g hg x.val (H.killed x.prop)

variable (odd : 2 < p) (θ : Labels F p a) (s : Finset Marked)
    {W : Pool N H} (w : usable N H (testKernel φ) odd θ s W)

include w in
theorem visible (y) (hy : y ∈ W) (h : ∀ g ∈ φ.ker, y (r g) = 0) : y = 0 := by
  apply w.detected y hy
  intro g hg
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using h (back g) hg

abbrev target : Space p φ :=
  readers (representation N H) r φ (fixed_action N H φ base) cyc W w.finite w.crossed

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.testKernel
#print axioms MRScout.Residual.Blocks.open_over
#print axioms MRScout.Residual.Blocks.fixed_action
#print axioms MRScout.Residual.Blocks.visible
#print axioms MRScout.Residual.Blocks.target
