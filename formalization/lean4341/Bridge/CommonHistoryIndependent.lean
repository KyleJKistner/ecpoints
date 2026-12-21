import Bridge.CommonHistoryPacket
import Bridge.CurveJoint

/-!
# All residual tuple values on the joint kernel of the exposed record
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


namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)


theorem independent :
    LinearIndependent (ZMod p) (fun i => (b i).val) := by
  let H := Higher.tupleSel E p k (decode p k χ)
  exact b.linearIndependent.map' H.subtype (LinearMap.ker_eq_bot.mpr H.subtype_injective)

/-- Residual independence is the independence of the original basis in
absolute cohomology. No new choice of classes or basis change is used. -/
theorem residual_values {H : Type*} [CommGroup H]
    (hi : (Curve.residual E p).IsIrreducible)
    (φ : North.GQ →* H) (y : Fin d → Leaf p) :
    ∃ u : (Curve.joint E p φ).ker,
      ∀ i, Prefix.reduce (priorResidue q r p) (a.x.x.global (π a.s u.val) i) = y i := by
  obtain ⟨u,hu,hφ,hy⟩ := Curve.joint_values E p odd hi φ _ (independent (b := b)) y
  have hm : u ∈ (Curve.joint E p φ).ker := by
    apply MonoidHom.mem_ker.mpr
    exact Prod.ext (Units.ext hu) hφ
  refine ⟨⟨u,hm⟩,fun i => ?_⟩
  obtain ⟨z,hz,eq⟩ := a.x.reps i
  have h := hy i
  rw [← eq, residualEval_mk, hz] at h
  exact h

#print axioms residual_values

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
