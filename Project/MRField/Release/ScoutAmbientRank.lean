import MRField.Release.ScoutAmbientInput
import MRField.SpecialCover

/-!
# The rank and gain of the actual sampling process

At fixed p, height and lattice depth a single constant works for
every candidate quotient, block, set of distinct sites and assignment
of labels. It is chosen before observing the experiment.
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
variable (T : Subgroup (GK (Arch.number F))) [T.Normal] (odd : 2 < p)
  (θ : Labels F p a) (s : Finset Marked)

theorem rank_gain (op : IsOpen (T : Set (GK B))) :
    ∃ c : ℕ, ∀ θ : Labels F p a, ∀ s : Finset Marked,
      Set.InjOn (MRField.Ambient.site F) s →
      ∃ W : Pool N H, usable N H T odd θ s W ∧
        (rnk N H θ s : ℤ) - finrank k W ≤ ∑ v ∈ s, gain N H θ v + c :=
  estimate N H T odd op

variable (A a l) in
theorem uniform_rank_gain (op : IsOpen (T : Set (GK B))) :
    ∃ c : ℕ, ∀ N : Candidates A p a l, ∀ H : Block N,
      ∀ θ : Labels F p a, ∀ s : Finset Marked,
      Set.InjOn (MRField.Ambient.site F) s →
      ∃ W : Pool N H, usable N H T odd θ s W ∧
        (rnk N H θ s : ℤ) - finrank k W ≤ ∑ v ∈ s, gain N H θ v + c := by
  let I := Σ N : Candidates A p a l, Block N
  let _ := Fintype.ofFinite I
  choose budget hb using fun i : I => rank_gain i.1 i.2 T odd op
  refine ⟨Finset.univ.sup budget,fun N H θ s uniq => ?_⟩
  obtain ⟨W,w,h⟩ := hb ⟨N,H⟩ θ s uniq
  exact ⟨W,w,h.trans (add_le_add_right
    (Int.ofNat_le.mpr (Finset.le_sup (f := budget) (Finset.mem_univ ⟨N,H⟩))) _)⟩

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.rank_gain
#print axioms MRScout.Residual.Blocks.uniform_rank_gain
