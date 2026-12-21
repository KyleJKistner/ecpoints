import Bridge.CommonHistoryObserved
import Bridge.CommonHistoryExponent

/-!
# The observation kernel over the residual field has exponent dividing p²
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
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


local notation "R" => OldRing p r q
local notation "T" => Subtype (· ∈ earlier r q)
local notation "ζ" => priorSigns q r η
local notation "J" => jointSubgroup E q r η
local notation "σ₀" => priorResidue q r p
open Selmer.Frobenius Selmer.Coprime
open Selmer.SwitchRing.Frame (form)

theorem header_power {g : North.GQ} (hg : Curve.residual E p g = 1) :
    a.W.header a.L (π a.s g ^ p.val) = 1 := by
  rw [map_pow]
  apply Prod.ext
  · change (a.W.header a.L (π a.s g)).1 ^ p.val = 1
    have e : (a.W.header a.L (π a.s g)).1 = 1 :=
      Units.ext ((action_π E p a.W.allowed g).trans hg)
    rw [e,one_pow]
  · exact SwitchRing.switches_pow (a.W.header a.L (π a.s g)).2

/-- One p-th power kills the earlier directions. A second kills
both the affine cocycle coordinates and the corrected primitives. -/
theorem observation_power {g : North.GQ} (hg : Curve.residual E p g = 1) :
    a.observation g ^ (p.val ^ 2) = 1 := by
  have hz : (p.val : R) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg
      (algebraMap (ZMod p) R) (ZMod.natCast_self p.val)
  rw [pow_two,pow_mul,observation,MonoidHom.comp_apply,← map_pow]
  exact HistoryExponent.recording_power a.record odd hz _ (a.header_power hg)

open ECPoints.Curve.Record
variable (n : ℕ)

abbrev combined := a.observation.prod (level p n)

theorem combined_lc : IsLocallyConstant (a.combined n) :=
  a.observation_lc.prodMk (level_lc p n)

theorem combined_kernel :
    (a.combined n).ker ≤ (Curve.joint E p (level p n)).ker := by
  intro g hg
  have he := MonoidHom.mem_ker.mp hg
  have ho : a.observation g = 1 := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have hx := (a.captures g 1 (ho.trans (map_one a.observation).symm)).1
  exact MonoidHom.mem_ker.mpr
    (Prod.ext (Units.ext (hx.trans (map_one _))) h₂)

abbrev overLinear := (a.combined n).comp (Curve.joint E p (level p n)).ker.subtype

theorem overLinear_power (u : (a.overLinear n).range) :
    u ^ (p.val ^ 2) = 1 := by
  obtain ⟨_,g,rfl⟩ := u
  have hg := MonoidHom.mem_ker.mp g.property
  have ht : Curve.residual E p g.val = 1 := congrArg Units.val (congrArg Prod.fst hg)
  have hl : level p n g.val = 1 := congrArg Prod.snd hg
  apply Subtype.ext
  change (a.observation g.val,level p n g.val) ^ (p.val ^ 2) = 1
  exact Prod.ext (a.observation_power ht) (by
    change level p n g.val ^ (p.val ^ 2) = 1
    rw [hl,one_pow])

theorem overLinear_group : IsPGroup p.val (a.overLinear n).range :=
  fun u => ⟨2,a.overLinear_power n u⟩

#print axioms observation_power
#print axioms combined_kernel
#print axioms overLinear_group

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
