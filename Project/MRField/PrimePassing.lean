import MRField.ReadPower
import MRField.Release.ScoutAmbientBase
import MRField.FrobAtSlot
import MRField.SplitGraph

/-! # Reading a sampled prime at any actual marking with any allowed label -/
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

def split_ready : Prop :=
  ∀ y : X j, R.split j = true →
    let v := R.place j y
    (∀ g ∈ groupAt F v, b.π g = 1) ∧ Good A p v.1 ∧
      primitiveAt F (R.θ (update x j y)) v

local notation "S" => MRField.Ambient.primal N H (R.θ x) (R.sites u x) (b.trivial N)
local notation "Y" => target N H b.π (b.trivial N) b.cycl odd (R.θ x) (R.sites u x)

theorem power_passes (hj : j ∉ u) (hl : R.live j) (ready : split_ready N R b j x)
    {W : Pool N H} (w : usable N H (testKernel b.π) odd (R.θ x) (R.sites u x) W)
    (y : X j) (g : GK B)
    (hg : primeElement (MRField.Ambient.site F (R.place j y)) g)
    (hit : Surjective ((S).x (back g))) (read : ∃ e, (Y w).x (back g) e ≠ 0) :
    ¬ R.board.bad H u j x y := by
  let v := R.place j y
  obtain ⟨γ,hγ,τ,n,eq⟩ := hg v.2 rfl
  have hmem : back γ ∈ region v.2 F := ⟨γ,hγ.mem_decompAt,rfl⟩
  have hp : realizes N R j x y (back γ)⁻¹ := by
    refine ⟨(region v.2 F).inv_mem hmem,fun enabled => ?_⟩
    obtain ⟨triv,good,hpr⟩ := ready y enabled
    obtain ⟨sec,cycl⟩ := b.local_hypotheses N v triv
    obtain ⟨σ,hσ,hres⟩ := (isGeoFrobK_iff ..).mp hγ
    obtain ⟨_,⟨_,⟨i,hi,rfl⟩,rfl⟩,label⟩ := hpr
    exact ⟨sec,good,cycl,σ,hσ,by rw [map_inv,map_inv,hres],i,hi,label⟩
  rw [eq,MulAut.conj_apply,map_mul,map_mul,map_pow,map_inv] at hit read
  exact not_not.mpr (successful_power N H b.π (b.trivial N) b.cycl odd (R.θ x) (R.sites u x) w
    (R.θ (update x j y)) v (R.previous u j hj x y)
    (new_choice N R u j x hj hl y _ hp)
    (fun h => (ready y h).1 _ hmem) (back τ) n hit read)

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.power_passes
