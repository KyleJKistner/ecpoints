import Bridge.CommonHistoryMargin
import Bridge.CommonHistoryEstimate

/-!
# The actual matrix test is invariant over the cyclotomic base
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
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


open OAI.NumberTheory.RankCircuits
open ECPoints.Curve.Record
open Module IntermediateField
variable (n : ℕ)
local notation "C₀" => cut (level p n)
local notation "L₀" => Kummer.linearField E p n
local notation "M₀" => a.observedField n

open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open FrobeniusAverage
local notation "R₀" => OldRing p r q

theorem cutoff (x y : BaseGal p n)
    (h : x.val⁻¹*y.val ∈ (M₀).fixingSubgroup) :
    a.relativeObs n x = a.relativeObs n y := by
  have hi : x⁻¹*y ∈ (a.relativeObs n).ker := by
    rw [a.relative_ker n]
    exact h
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hi
  exact hi

def target (Z : Matrix (Fin d) (Fin d) R₀) (w : a.record.Q) : Prop :=
  a.seen w ∧ a.record.descend.value w = Z

theorem seen_class (x y : BaseGal p n) :
    a.seen (a.relativeObs n (y⁻¹*x*y)) ↔ a.seen (a.relativeObs n x) := by
  change a.seen (a.observation (y.val⁻¹*x.val*y.val)) ↔ a.seen (a.observation x.val)
  rw [a.seen_iff,a.seen_iff,residual_silent_iff,residual_silent_iff]
  constructor
  · exact fixed_of_conj E p x.val y.val
  · intro h
    apply fixed_of_conj E p _ y.val⁻¹
    rwa [inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
      mul_assoc,mul_inv_cancel,mul_one]

theorem target_class (Z : Matrix (Fin d) (Fin d) R₀) (x y : BaseGal p n) :
    a.target Z (a.relativeObs n (y⁻¹*x*y)) ↔ a.target Z (a.relativeObs n x) := by
  unfold target
  rw [a.seen_class n]
  refine and_congr_right fun h => ?_
  change a.record.descend.value (a.observation (y.val⁻¹*x.val*y.val)) = Z ↔
    a.record.descend.value (a.observation x.val) = Z
  have hx : Curve.Silent E p x.val := (a.seen_iff x.val).mp h
  have hy : a.absolute.χ y.val⁻¹ = 1 := by
    rw [a.cyclotomic,map_inv,split_base,inv_one,Units.val_one,map_one]
  have hc := a.absolute.value_class (a.silent_base (g := x) hx) hy
  rw [inv_inv] at hc
  exact iff_of_eq (congrArg (fun z => z = Z)
    ((a.recording_value (y.val⁻¹*x.val*y.val)).trans
      (hc.trans (a.recording_value x.val).symm)))

theorem target_event {A : Type*} [CommGroup A]
    (ψ : BaseGal p n →* A) (z : A) (Z : Matrix (Fin d) (Fin d) R₀) :
    a.success ψ z Z = (fun x => a.target Z x.val.1 ∧ x.val.2 = z) := by
  ext x
  unfold success condition target
  tauto

#print axioms target_class

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
