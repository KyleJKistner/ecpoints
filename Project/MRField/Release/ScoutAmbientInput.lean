import MRField.IndependentLabels
import MRField.Release.ScoutBlockCut
import MRField.Release.ScoutBlockEstimate

/-!
# Actual block spaces and independent local labels

The global and local additive groups are those of the sampling
process. No choice of compatible global twist or of representatives
modulo coboundaries is needed to invoke the uniform estimate.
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

abbrev vector : Module k H.H :=
  AddCommGroup.zmodModule (fun x => Subtype.ext ((neutral N).killed_first (H.killed x.property)))

attribute [local instance] vector

omit [NumberField F] in
theorem stable (g : SAV.GK F) (x : N.Space) (hx : x ∈ H.H) :
    (neutral N).action.act g x ∈ H.H := H.stable g hx

abbrev representation := Transport.action p H.H (neutral N).action (stable N H)

abbrev CoeffDual := Dual k H.H
abbrev Pool := Submodule k (GK B → CoeffDual N H)

variable (T : Subgroup (GK (Arch.number F))) [T.Normal] (odd : 2 < p)
  (θ : Labels F p a) (s : Finset Marked)

abbrev usable (W : Pool N H) : Prop :=
  Transport.tests p H.H (neutral N).action (stable N H) (Good A p) s (MRField.Ambient.cut N H θ) T odd W

abbrev score (v : Marked) : ℤ := Transport.shift p H.H (MRField.Ambient.cut N H θ) v

theorem estimate (op : IsOpen (T : Set (GK B))) :
    ∃ c : ℕ, ∀ θ : Labels F p a, ∀ s : Finset Marked,
      Set.InjOn (MRField.Ambient.site F) s →
      ∃ W : Pool N H, usable N H T odd θ s W ∧
        (Nat.log p (Nat.card (space N H θ s)) : ℤ) - finrank k W ≤
          ∑ v ∈ s, score N H θ v + c := by
  have := block_finite N H
  obtain ⟨c,bound⟩ := Transport.estimate p H.H (neutral N).action (stable N H)
    (Good A p) T odd op (good_primes A p)
  refine ⟨c,fun θ s uniq => ?_⟩
  exact bound s uniq (space N H θ s) (MRField.Ambient.cut N H θ)
    (finite_space N H θ s) (fun v => (small_cut N H θ v).1)
    (fun _ hz => hz.1) (fun _ hz => hz.2.1)
    (fun _ _ hz => hz.2)
    (fun v => Transport.all_boundaries N H (groupAt F v) (θ v))
    (fun _ hz => hz.2.2.1) (fun _ hz => hz.2.2.2)

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.vector
#print axioms MRScout.Residual.Blocks.stable
#print axioms MRScout.Residual.Blocks.representation
#print axioms MRScout.Residual.Blocks.CoeffDual
#print axioms MRScout.Residual.Blocks.Pool
#print axioms MRScout.Residual.Blocks.usable
#print axioms MRScout.Residual.Blocks.score
#print axioms MRScout.Residual.Blocks.estimate
