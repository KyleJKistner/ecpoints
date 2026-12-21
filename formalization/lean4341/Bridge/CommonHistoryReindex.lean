import Bridge.CommonHistoryStep

/-!
# Erase the ambient slot embedding from the field exposed at the next step
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

attribute [local instance] arrayStar ReadRing.finite ReadRing.module_finite

variable {p : Nat.Primes} {k j l d : ℕ} {I : Type}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (r : Fin j × Fin l → ℕ)
    (U : Finset Nat.Primes) (η : ↥(earlier r q) → ProfileChar p k)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val)


/-- Only the abstract positions matter before the next successful slot
is located in a (possibly larger) ambient array. -/
abbrev Prior := Packet E χ (Function.Embedding.refl (Fin j × Fin l)) q r U η b odd

namespace Packet
variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)

private def straighten (place : Fin j × Fin l ↪ I) (r : Fin j × Fin l → ℕ)
    (q : Fin j × Fin l) :
    ↥(earlier r q) ≃ Set.range (previous place r q) :=
  Equiv.ofInjective _ (previousPositions place q r).injective

variable {I' : Type} (u : Fin j × Fin l ↪ I')

local notation "toOld" => Equiv.trans (Equiv.symm (straighten u r q)) (straighten place r q)

def change : a.W.Directions (Set.range (previous u r q)) where
  δ i := a.L.δ ((toOld) i)
  lc i := a.L.lc ((toOld) i)
  acts g h he := by
    apply a.L.acts
    refine Prod.ext (Units.ext (History.head_action _ _ he)) ?_
    apply Multiplicative.toAdd.injective
    funext i
    obtain ⟨z,rfl⟩ := (toOld).surjective i
    exact congrArg Neg.neg (History.head_characters _ _ he z)

def reindex : Packet E χ u q r U η b odd where
  s := a.s
  support := a.support
  sites := a.sites
  image := a.image
  W := a.W
  x := a.x
  symm := a.symm
  L := a.change u
  values i g := by
    change a.L.δ ((toOld) (straighten u r q i)) (.ofMul (π a.s g)) = _
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact a.values i g

theorem readout_reindex (φ : ProfileChar p k) (left right : Nat.Primes) :
    (a.reindex u).readout φ left right = a.readout φ left right := rfl

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.Packet.reindex
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.Packet.readout_reindex
