import Bridge.CommonHistoryGeneratorValue
import Bridge.CommonHistoryRationalEstimate

/-!
# Recorded old matrices survive a simultaneous change of generator and mark
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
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

open FrobeniusAverage
local notation "R₀" => OldRing p r q

theorem seen_generators (x y : BaseGal p n) (δ : North.GQ) (i m : ℕ)
    (_hd : (level p n δ).val = (i : ZMod (p.val ^ (n+1))))
    (hr : y.val = δ⁻¹ * x.val^i * δ)
    (hb : (a.relativeObs n x ^ i) ^ m = a.relativeObs n x) :
    a.seen (a.relativeObs n y) ↔ a.seen (a.relativeObs n x) :=
  quiet_generators E p n (a.relativeObs n) a.seen (fun t => a.seen_iff t.val) x y δ i m hr hb

theorem cyclotomic_generator (δ : North.GQ) (i : ℕ)
    (hd : (level p n δ).val = (i : ZMod (p.val ^ (n+1)))) :
    a.record.descend.χ (a.observation δ) = (i : R₀) := by
  change a.absolute.χ δ = _
  rw [a.cyclotomic,← level_mod p n δ]
  let t := dvd_pow_self p.val (Nat.succ_ne_zero n)
  change algebraMap (ZMod p) R₀ (ZMod.castHom t (ZMod p) (level p n δ).val) = _
  rw [hd,map_natCast,map_natCast]

theorem target_generators (Z : Matrix (Fin d) (Fin d) R₀)
    (x y : BaseGal p n) (δ : North.GQ) (i m : ℕ)
    (hd : (level p n δ).val = (i : ZMod (p.val ^ (n+1))))
    (hr : y.val = δ⁻¹ * x.val^i * δ)
    (hb : (a.relativeObs n x ^ i) ^ m = a.relativeObs n x) :
    a.target Z (a.relativeObs n y) ↔ a.target Z (a.relativeObs n x) := by
  unfold target
  rw [a.seen_generators n x y δ i m hd hr hb]
  refine and_congr_right fun h => ?_
  have hs : a.record.descend.Silent (a.relativeObs n x) :=
    a.silent_base (g := x) ((a.seen_iff x.val).mp h)
  let u : Weight.Power (a.relativeObs n x) := ⟨i,m,hb⟩
  have e := value_compensated a.record.descend hs u (a.observation δ)
    (a.cyclotomic_generator n δ i hd)
  change a.record.descend.value (a.observation y.val) = Z ↔ _
  rw [hr,map_mul,map_mul,map_inv,map_pow]
  exact iff_of_eq (congrArg (fun t => t = Z) e)

#print axioms target_generators

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
