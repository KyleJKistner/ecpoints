import MRField.Release.ScoutAmbientReaders
import MRField.BlockCompare
import MRField.RowSuccess

/-!
# Joint tests with a linear cost in the dual coefficient dimension

A rank gap to each proper stable block covers the primal tests.
The witnesses are already detected on the fixed kernel, so the
dual cost is independent of the cardinality of the base quotient.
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

theorem select [Fintype D] {d : ℕ} {m : ℝ}
    (room : d + (Fintype.card D : ℝ) * Nat.log p (Nat.card H.H) ≤ m)
    (room' : (((finrank k H.H + 1 : ℕ) : ℝ) * d) ≤ m)
    (gap : ∀ V : Block N, V.H < H.H → m + rnk N V θ s ≤ (rnk N H θ s : ℝ))
    (large : m ≤ (finrank k W : ℝ)) :
    ∃ q : Lists S Y d, ∀ j, independent (value (MRField.Detection.tests S) q j) φ := by
  have : Finite (S).H := block_finite N H
  have : Module.Finite k (S).H := Module.Finite.of_finite
  have : Finite H.H := block_finite N H
  have : Module.Finite k H.H := Module.Finite.of_finite
  let lower : Set ℝ := {x | m + x ≤ finrank k (S).E}
  have bound : d + (Fintype.card D : ℝ) * finrank k (S).H ≤ m := by
    rw [finrank_log]
    exact room
  have low : ∀ U, ScalarRows.stable S U → U ≠ ⊤ →
      (finrank k (project S U).ker : ℝ) ∈ lower := by
    intro U hu hn
    obtain ⟨V,hv,he⟩ := smaller N H θ s base U hu hn
    change m + (finrank k (project S U).ker : ℝ) ≤ finrank k (S).E
    rw [he,primal_dim]
    exact gap V hv
  let cost := basis_cost (representation N H) r φ (fixed_action N H φ base) cyc W
    w.finite w.crossed (visible N H φ odd θ s w) d m room'
  exact produce (MRField.Detection.tests S) tests_all (available S (lower := lower) bound low) cost
    (fun _ hr => hr) large

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.select
