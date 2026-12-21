import Bridge.CommonHistoryFactors

/-!
# Arithmetic realization of one successful right trial
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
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


open ECPoints.PowerLocal.Replacement
open ECPoints.Curve.Record
open Filter
local notation "N" => p.val ^ (k+1)
local notation "Y" => Multiplicative (ZMod (p.val ^ (k+1)))

variable {n : ℕ} {v w : Nat.Primes}
    {B : Finset Nat.Primes} {z : B → Multiplicative (ZMod (p.val ^ (k+1)))}
    {α β : ProfileChar p k}
    (A : ECPoints.PowerLocal.Replacement.Auxiliary E p k B z v α)
    (D : ECPoints.PowerLocal.Replacement.Auxiliary E p k B z w β)

variable {V : ResidualMatrix p d}
include A

/-- A rational conjugacy condition gives a successful mark with the
correct orientation at all active, bad and coefficient places in B. -/
theorem realize (hk : k ≤ n) (hw : Quiet E p w) (out : w ∉ B) (ne : v ≠ w)
    (τ : North.GQ) (hg : a.hit (v := v) B z (-inertiaValue α v) V n (τ⁻¹ * Frob w * τ)) :
    p.val ^ (n+1) ∣ w.val-1 ∧
      ∃ β : ProfileChar p k, ECPoints.PowerLocal.Replacement.Auxiliary E p k B z w β ∧
        a.readout (β/α) v w = priorTarget q V r := by
  have hl := hg.1
  rw [map_mul,map_mul,map_inv,mul_comm (level p n τ)⁻¹,mul_assoc,inv_mul_cancel,mul_one] at hl
  have hs := (level_frob p n hw.away).mp hl
  have sp : (N) ∣ w.val-1 := (pow_dvd_pow p.val (Nat.succ_le_succ hk)).trans hs
  let β := oriented sp (level p k τ)⁻¹
  have hb : ECPoints.PowerLocal.Replacement.Auxiliary E p k B z w β :=
    ⟨out,hw,oriented_lc _ _,oriented_away _ _,oriented_full _ _,fun i =>
      conjugate p k sp τ (Mode.root_pow p _ i.val)
        (fun e => out (e ▸ i.property)) (z i) (hg.2.2.2 i)⟩
  refine ⟨hs,β,hb,a.oriented_read (β/α) (pair_left hb ne) ?_ one_ne_zero ?_ hg.2.2.1 rfl⟩
  · rw [pair_right A ne]
    simpa only [one_mul,map_one,Units.val_one] using orientation_cancel sp 1 τ
  · apply a.silent _ ((residual_silent_iff E p _).mp hg.2.1)
    rw [← level_mod p n,hg.1,map_one]

/-- Arbitrarily late primes work at any fixed stage. This is a
qualitative result. Uniform lower bounds in prescribed intervals
require the analytic conditional counting estimate. -/
theorem frequently_success (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) (hV : Shape j V) (hk : k ≤ n) :
    ∃ᶠ w : Nat.Primes in cofinite, v ≠ w ∧ p.val ^ (n+1) ∣ w.val-1 ∧
      ∃ β : ProfileChar p k, ECPoints.PowerLocal.Replacement.Auxiliary E p k B z w β ∧
        a.readout (β/α) v w = priorTarget q V r := by
  obtain ⟨g,hg⟩ := a.exists_hit B z (-inertiaValue α v) V hi wit A.quiet (marked_split A) hV hk
  have ht : North.cycl₁ p g = 1 := by rw [← level_mod p n,hg.1,map_one]
  have hf := frequently_test E p B.finite_toSet g hg.2.1 ht
    (a.near_hit B z (-inertiaValue α v) V hg)
  apply (hf.and_eventually (eventually_cofinite_ne v)).mono
  rintro w ⟨⟨out,hw,_,τ,he,_⟩,ne⟩
  exact ⟨ne.symm,a.realize A hk hw out ne.symm τ he⟩

#print axioms realize
#print axioms frequently_success

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
