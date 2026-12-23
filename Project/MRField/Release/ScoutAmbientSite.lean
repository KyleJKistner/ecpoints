import MRField.Release.ScoutAmbientSelect
import MRField.RankRestriction

/-!
# Passing a sampled place through the actual row evaluations

Old labels need agree only on the old decomposition groups.
The split case is the only one requiring an inertia phase.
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

variable (η : Labels F p a) (v : Marked)
local notation "G" => localGal B (Sigma.snd v)
local notation "π₁" => resK B (Sigma.snd v)

def geometric (flag : Bool) (g : SAV.GK F) : Prop :=
  g ∈ groupAt F v ∧
  (flag = true →
    Transport.split_second N (groupAt F v) ∧ v ∉ s ∧
    Set.InjOn (MRField.Ambient.site F) (insert v s : Finset Marked) ∧
    Good A p v.1 ∧ (∀ t ∈ decompAt B v.2, ECPoints.Global.tateLine B p t = 1) ∧
    ∃ σ : G, IsGeoFrob σ.val (resCard B v.2) ∧ g = back (π₁ σ⁻¹) ∧
    ∃ i : G, i.val ∈ inertia v.1.val ∧ η v (back (π₁ i)) = (generator (p^(a+1)))⁻¹)

include w in
theorem change_labels (he : same s η θ) : usable N H (testKernel φ) odd η s W := by
  have equal :
      (fun t : s => Transport.local_space p H.H t.val (MRField.Ambient.cut N H η t.val)) =
      (fun t : s => Transport.local_space p H.H t.val (MRField.Ambient.cut N H θ t.val)) := by
    funext t
    rw [same_cut N H η θ t.val (he t.val t.prop)]
  unfold usable Transport.tests
  rw [equal]
  exact w

theorem successful (he : same s η θ) {flag : Bool} {g : SAV.GK F}
    (place : geometric N s η v flag g)
    (hit : Surjective ((S).x g)) (read : ∃ e, (Y).x g e ≠ 0) :
    Nat.card H.H ≤ Nat.card (seen F v (space N H θ s)) ∧
      (flag = true → misses N H η s v) := by
  constructor
  · refine old_image N H θ s v ⟨g,place.1⟩ ?_
    intro h
    obtain ⟨z,hz⟩ := hit h
    exact ⟨z.val,z.prop,congrArg (fun t : H.H => t.val) hz⟩
  intro enabled
  obtain ⟨fixed,fresh,uniq,hv,cycl,σ,fr,hg,i,hi,label⟩ := place.2 enabled
  obtain ⟨y,hy⟩ := read
  have nonzero : y.val (π₁ σ⁻¹) ≠ 0 := by
    change y.val (Arch.group F g) ≠ 0 at hy
    rw [hg, MulEquiv.apply_symm_apply] at hy
    exact hy
  exact strict_image N H (testKernel φ) odd η s v fixed
    (change_labels N H φ odd θ s w η he) fresh uniq hv cycl fr y.prop nonzero i hi label

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.geometric
#print axioms MRScout.Residual.Blocks.change_labels
#print axioms MRScout.Residual.Blocks.successful
