import Bridge.CommonHistoryGoal

/-!
# Observed right Frobenius and its conjugation factor
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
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

abbrev observation : North.GQ →* a.record.Q := a.record.π.comp (π a.s)

theorem observation_lc : IsLocallyConstant a.observation :=
  (IsLocallyConstant.iff_eventually_eq _).mpr
    (fun g => (π_continuous a.s).continuousAt.eventually (a.ready.2.1 (π a.s g)))

theorem observation_onto : Function.Surjective a.observation :=
  a.record.onto.comp (π_surjective a.s)

theorem observation_degree :
    Nat.card a.record.Q ≤ Nat.card (History.LinearGroup p) * p.val ^ (earlier r q).card *
      Nat.card (OldRing p r q) ^ (2 * d + d ^ 2) := by
  have he : Function.Injective (previous place r q) := (previousPositions place q r).injective
  have h : Nat.card (Set.range (previous place r q)) = (earlier r q).card := by
    rw [← Nat.card_congr (Equiv.ofInjective _ he), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (a.W.recorded_degree a.L odd a.x.x a.sites).trans_eq
    (congrArg (fun n => Nat.card (History.LinearGroup p) * p.val ^ n *
      Nat.card (OldRing p r q) ^ (2 * d + d ^ 2)) h)

theorem observation_unramified (v : Nat.Primes) (hv : v ∉ priorSupport E χ ∅ U)
    (g : North.GLoc v) (hg : g ∈ North.inertia v) :
    a.observation (North.loc v g) = 1 := by
  rw [observation,MonoidHom.comp_apply,π_inertia (s := a.s) v (fun h => hv (a.support ▸ h)) g hg,map_one]

theorem observed_equal {g h : North.GQ} (he : a.observation g = a.observation h) :
    a.absolute.value g = a.absolute.value h := by
  rw [← a.recording_value g, ← a.recording_value h]
  exact congrArg a.record.descend.value he

theorem at_eq (v : Nat.Primes) : a.atPrime v = a.absolute.value (Frob v) :=
  (a.record.value (History.frobenius a.s v)).trans (a.frobenius_value v)

/-- A rational conjugate of the prescribed Frobenius may rescale the
matrix. This is exactly the factor canceled by the transported mark. -/
theorem observed_conjugate {g τ : North.GQ} {w : Nat.Primes}
    (hg : a.absolute.Silent g)
    (he : a.observation (τ⁻¹ * Frob w * τ) = a.observation g) :
    a.atPrime w = algebraMap (ZMod p) R (North.cycl₁ p τ).val • a.absolute.value g := by
  have hc : a.observation (Frob w) = a.observation (τ * g * τ⁻¹) := by
    rw [map_mul, map_mul, ← he]
    simp only [map_mul, map_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
  rw [a.at_eq,a.observed_equal hc,a.absolute.value_conj hg,a.cyclotomic]

#print axioms observation_lc
#print axioms observation_unramified
#print axioms observed_conjugate

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
