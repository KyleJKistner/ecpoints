import MRField.Release.ScoutAmbientInput

/-!
# A successful primal reading gives the old image bound

The existing row selection supplies surjectivity at one element.
Evaluating the entire local image there gives the cardinality needed
by the rank drift calculation.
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

variable (θ : Labels F p a) (s : Finset Marked) (v : Marked)

theorem old_image (t : groupAt F v)
    (hit : ∀ h : H.H, ∃ z ∈ space N H θ s, z t.val = h.val) :
    Nat.card H.H ≤ Nat.card (seen F v (space N H θ s)) := by
  have := finite_space N H θ s
  let P := space N H θ s
  let L := seen F v P
  have valid (f : L) : f.val t ∈ H.H := by
    obtain ⟨z,hz,e⟩ := f.property
    rw [← e]
    exact hz.2.1 t.val
  let eval : L → H.H := fun f => ⟨f.val t,valid f⟩
  have onto : Surjective eval := by
    intro h
    obtain ⟨z,hz,e⟩ := hit h
    exact ⟨⟨loc F N.Space v z,z,hz,rfl⟩,Subtype.ext e⟩
  have : Finite L := by
    let j : P → L := fun z => ⟨loc F N.Space v z.val,z.val,z.property,rfl⟩
    apply Finite.of_surjective j
    rintro ⟨f,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  exact Nat.card_le_card_of_surjective eval onto

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.old_image
