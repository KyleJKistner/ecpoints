import Bridge.CommonHistoryCutTarget
import Bridge.CommonHistoryExposed

/-!
# A record chosen using the exposed data alone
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

/-- The parameters include neither a full replacement tuple nor its
ambient support, amplitudes, marks or coefficient specialization. -/
structure Packet where
  s : Set Nat.Primes
  support : s = priorSupport E χ ∅ U
  sites : Finset s
  image : sites.image Subtype.val = U
  W : Source E p s (CommonHistory.tests E p k (decode p k χ)) (priorWeight q r p k η)
  x : W.Lift (priorResidue q r p) (fun i => (b i).val)
  symm : (W.table odd sites x.x).Symmetric
  L : W.Directions (Set.range (previous place r q))
  values : ∀ i g, L.δ ⟨previous place r q i,⟨i,rfl⟩⟩ (.ofMul (π s g)) =
    fieldReduction p k (decode p k (η i) (.ofMul g))

namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)

abbrev record := a.W.recording a.L odd a.x.x a.sites

abbrev sampling := a.W.sampling a.L odd a.x.x a.sites

theorem ready :
    Finite a.record.Q ∧ LC₁ (𝓝) a.record.π ∧ a.record.descend.Symmetric :=
  ⟨a.W.recorded_finite a.L odd a.x.x a.sites, a.W.recorded_lc a.L odd a.x.x a.sites,
    Recording.preserves_symmetry _ a.symm⟩

theorem degree :
    Module.finrank ℚ a.sampling.K ≤ Nat.card (History.LinearGroup p) * p.val ^ (earlier r q).card *
      Nat.card (OldRing p r q) ^ (2 * d + d ^ 2) := by
  have he : Function.Injective (previous place r q) := (previousPositions place q r).injective
  have h : Nat.card (Set.range (previous place r q)) = (earlier r q).card := by
    rw [← Nat.card_congr (Equiv.ofInjective _ he), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  exact (a.W.degree a.L odd a.x.x a.sites).trans_eq
    (congrArg (fun n => Nat.card (History.LinearGroup p) * p.val ^ n *
      Nat.card (OldRing p r q) ^ (2 * d + d ^ 2)) h)

theorem contains : (tateRoot p.val : ℂ) ∈ a.sampling.K :=
  a.W.contains a.L odd a.x.x a.sites

theorem unramified (v : Nat.Primes) (hv : v ∉ priorSupport E χ ∅ U)
    (i : qbar →+* Qpbar v) (g : GQp v) (hg : g ∈ North.inertia v) :
    resQ i g ∈ GK a.sampling.K :=
  a.W.unramified a.L odd a.x.x a.sites v (fun h => hv (a.support ▸ h)) i g hg

theorem captures (g h : North.GQ)
    (he : a.record.π (π a.s g) = a.record.π (π a.s h)) :
    Curve.residual E p g = Curve.residual E p h ∧
      ∀ i, fieldReduction p k (decode p k (η i) (.ofMul g)) =
        fieldReduction p k (decode p k (η i) (.ofMul h)) := by
  obtain ⟨u,t⟩ := a.W.capture a.L odd a.x.x a.sites _ _ he
  exact ⟨(action_π E p a.W.allowed g).symm.trans
    (u.trans (action_π E p a.W.allowed h)), fun i =>
      (a.values i g).symm.trans ((t _).trans (a.values i h))⟩

/-- Choice takes the exposed data and a proof that they admit a recording.
All proofs, even those obtained from different extensions, give the same
choice by proof irrelevance. -/
def choose (h : Nonempty (Packet E χ place q r U η b odd)) : Packet E χ place q r U η b odd :=
  Classical.choice h

theorem choose_eq (h h' : Nonempty (Packet E χ place q r U η b odd)) :
    choose h = choose h' := rfl

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.Packet.ready
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.Packet.degree
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.Packet.contains
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.Packet.unramified
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.Packet.captures
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.Packet.choose_eq
