import MRField.Release.ScoutAmbientSelect
import MRField.Release.ScoutAmbientSample

/-!
# The finite quotient for the selected rows is controlled uniformly

The target group is finite and its order depends only on the fixed
quotient, the coefficient group and the number of columns. Its
quotient map is locally constant.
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
variable {d : ℕ}
local notation "J" => MRField.Detection.indices S

local notation "Z" => Lists (I := J) S Y d
local notation "cardH" => Nat.card H.H

abbrev recorded (q : Z) := recordGroup S Y (Packet.first q) q.dual

theorem dual_card : Nat.card (Y).H = cardH := by
  have : Finite H.H := block_finite N H
  have : Module.Finite k H.H := Module.Finite.of_finite
  change Nat.card (Dual k H.H) = Nat.card H.H
  rw [Module.natCard_eq_pow_finrank (K := k),Module.natCard_eq_pow_finrank (K := k) (V := H.H),
    Subspace.dual_finrank_eq]

theorem index_card : Nat.card J + 1 = cardH := by
  have : Finite (S).H := block_finite N H
  have : Finite (Option J) := Nat.finite_of_card_ne_zero (by
    rw [Samples.count S]
    exact Nat.card_pos.ne')
  have : Finite J := Finite.of_injective some (fun _ _ e => Option.some.inj e)
  let _ := Fintype.ofFinite J
  have e := Samples.count S
  rw [Nat.card_eq_fintype_card,Fintype.card_option] at e
  rw [Nat.card_eq_fintype_card]
  exact e

theorem bounded_record [Finite D] (q : Z) :
    Finite (recorded N H φ base cyc odd θ s w q) ∧
    Nat.card (recorded N H φ base cyc odd θ s w q) ≤ Nat.card D * cardH ^ (cardH * d) := by
  have : Finite (S).H := block_finite N H
  have : Finite H.H := block_finite N H
  have : Finite (Y).H := Nat.finite_of_card_ne_zero (by
    rw [dual_card N H φ base cyc odd θ s w]
    exact Nat.card_pos.ne')
  have : Finite (Option J) := Nat.finite_of_card_ne_zero (by
    rw [Samples.count S]
    exact Nat.card_pos.ne')
  have : Finite J := Finite.of_injective some (fun _ _ e => Option.some.inj e)
  refine ⟨inferInstanceAs (Finite (recordGroup S Y (Packet.first q) q.dual)),?_⟩
  refine (record_bound S Y (Packet.first q) q.dual).trans ?_
  rw [Nat.card_prod,Nat.card_fin,dual_card N H φ base cyc odd θ s w]
  change Nat.card D * (cardH ^ (Nat.card J * d) * cardH ^ d) ≤ _
  rw [← pow_add,← Nat.succ_mul,Nat.succ_eq_add_one,index_card N H φ base θ s]

theorem continuous_record (lc : IsLocallyConstant φ) (q : Z) :
    IsLocallyConstant (Packet.down q) := by
  have : Finite (S).H := block_finite N H
  have : Finite (Option J) := Nat.finite_of_card_ne_zero (by
    rw [Samples.count S]
    exact Nat.card_pos.ne')
  have : Finite J := Finite.of_injective some (fun _ _ e => Option.some.inj e)
  apply record_lc S Y (Packet.first q) q.dual lc
  · intro i
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (Packet.first q i).prop.1.1 g] with t ht
    exact Subtype.ext ht
  intro j
  exact (w.crossed _ (q.dual j).prop).1.comp_continuous (Arch.continuous_group F)

end MRScout.Residual.Blocks
#print axioms MRScout.Residual.Blocks.recorded
#print axioms MRScout.Residual.Blocks.dual_card
#print axioms MRScout.Residual.Blocks.index_card
#print axioms MRScout.Residual.Blocks.bounded_record
#print axioms MRScout.Residual.Blocks.continuous_record
