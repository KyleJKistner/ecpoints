import MRField.Release.ScoutAmbientSplit
import MRField.Release.ScoutAmbientSeen
import MRField.BlockDrift

/-!
# One full digit of saving at a split step

The two success conditions are exactly the outputs of the primal
and dual row tests. The phase convention uses arithmetic Frobenius,
the inverse of the chosen geometric element.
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
variable (T : Subgroup (GK (Arch.number F))) (odd : 2 < p)
  (θ : Labels F p a) (s : Finset Marked)

variable (v : Marked) {W : Pool N H}
local notation "U" => groupAt F v
local notation "G" => localGal B (Sigma.snd v)
local notation "π₁" => resK B (Sigma.snd v)
local notation "γ" => (generator (p^(a+1)))⁻¹

variable (fixed : Transport.split_second N (groupAt F v))

variable (w : usable N H T odd θ s W)
    (fresh : v ∉ s) (uniq : Set.InjOn (MRField.Ambient.site F) (insert v s : Finset Marked))
    (hv : Good A p v.1) (cycl : ∀ g ∈ decompAt (Arch.number F) v.2, ECPoints.Global.tateLine (Arch.number F) p g = 1)
    {σ : localGal (Arch.number F) v.2}
    (fr : IsGeoFrob σ.val (resCard (Arch.number F) v.2))
    (i : localGal (Arch.number F) v.2) (hi : i.val ∈ inertia v.1.val)
    (label : θ v ((Arch.group F).symm (resK (Arch.number F) v.2 i)) = (generator (p^(a+1)))⁻¹)

include fixed w fresh uniq hv cycl fr hi label in
theorem saving
    (hit : ∀ h : H.H, ∃ z ∈ space N H θ s, z (back (π₁ σ⁻¹)) = h.val)
    (read : ∃ y ∈ W, y (π₁ σ⁻¹) ≠ 0) :
    (rnk N H θ (insert v s) : ℤ) ≤ rnk N H θ s + gain N H θ v - 1 := by
  obtain ⟨y,hy,hyv⟩ := read
  have old := old_image N H θ s v (Transport.restrictAt F v σ⁻¹) hit
  have miss : misses N H θ s v :=
    strict_image N H T odd θ s v fixed w fresh uniq hv cycl fr hy hyv i hi label
  exact drift N H θ s v true old (fun _ => miss)

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.saving
