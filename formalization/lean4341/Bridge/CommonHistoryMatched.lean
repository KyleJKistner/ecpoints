import Bridge.CommonHistoryObserved
import Bridge.PowerReplacementOrientation

/-!
# The oriented readout cancels the cyclotomic conjugation factor
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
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

theorem oriented_read {v w : Nat.Primes} {g τ : North.GQ} {x y : ZMod p.val}
    {V : ResidualMatrix p d} (φ : ProfileChar p k)
    (hx : inertiaValue φ v = x) (hy : inertiaValue φ w * (North.cycl₁ p τ).val = y)
    (hn : y ≠ 0) (hg : a.absolute.Silent g) (hz : a.absolute.value g = a.goal v x y V)
    (match₁ : a.observation (τ⁻¹ * Frob w * τ) = a.observation g) :
    a.readout φ v w = priorTarget q V r := by
  rw [a.readout_eq,a.at_eq v,a.observed_conjugate hg match₁,hz,
    smul_smul,← map_mul,neg_mul,hy,hx,a.goal_spec _ _ _ hn]

theorem inertia_ratio (φ ψ : ProfileChar p k) (v : Nat.Primes) :
    inertiaValue (ψ / φ) v = inertiaValue ψ v - inertiaValue φ v := by
  let f := ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k)) (ZMod p.val)
  change f ((ψ / φ) (North.loc v (North.tau v))).toAdd =
    f (ψ (North.loc v (North.tau v))).toAdd - f (φ (North.loc v (North.tau v))).toAdd
  rw [MonoidHom.div_apply, toAdd_div, map_sub]

theorem inertia_zero (φ : ProfileChar p k) {v : Nat.Primes}
    (h : φ (North.loc v (North.tau v)) = 1) : inertiaValue φ v = 0 :=
  congrArg Multiplicative.toAdd (reduced_one _ h)

theorem inertia_nonzero (φ : ProfileChar p k) {v : Nat.Primes} (hv : v ≠ p)
    (hc : IsLocallyConstant φ) (h : ∃ i ∈ North.inertia v, reducedCharacter φ (North.loc v i) ≠ 1) :
    inertiaValue φ v ≠ 0 :=
  tame_ne hv _ (reducedCharacter_lc hc) h

open ECPoints.Curve.Record
open ECPoints.PowerLocal.Replacement (oriented oriented_value tame_value)
theorem inertia_oriented {v : Nat.Primes} (sp : p.val ^ (k+1) ∣ v.val-1)
    (u : (ZMod (p.val ^ (k+1)))ˣ) :
    inertiaValue (oriented sp u) v = (down p k u).val := by
  let f := ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k)) (ZMod p.val)
  change f (oriented sp u (North.loc v (North.tau v))).toAdd = f u.val
  rw [oriented_value, tame_value, mul_one]

theorem orientation_cancel {w : Nat.Primes} (sp : p.val ^ (k+1) ∣ w.val-1)
    (u : (ZMod (p.val ^ (k+1)))ˣ) (τ : North.GQ) :
    inertiaValue (oriented sp (u * (level p k τ)⁻¹)) w * (North.cycl₁ p τ).val =
      (down p k u).val := by
  rw [inertia_oriented, ← level_mod p k τ, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]

#print axioms oriented_read
#print axioms orientation_cancel

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
