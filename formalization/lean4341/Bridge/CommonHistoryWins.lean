import Bridge.CommonHistoryRealize

/-!
# Infinitely many clean primitive right primes at each exposed prefix
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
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


variable {E χ place q r U η b odd}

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

/-- A positive qualitative assertion with no hypothesis on future
completions. In the empty prior case the test is vacuous. Its use on
a clean completed schedule is protected by PairSchedule.trial_admits. -/
theorem frequently_wins (χ : ProfileChar p k) (q : Fin j × Fin l)
    (r : Fin j × Fin l → ℕ) (U : Finset Nat.Primes) (η : ↥(earlier r q) → ProfileChar p k)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val) (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) (hV : Shape j V) (hk : k ≤ n) :
    ∃ᶠ w : Nat.Primes in cofinite, v ≠ w ∧ p.val ^ (n+1) ∣ w.val-1 ∧
      ∃ β : ProfileChar p k, ECPoints.PowerLocal.Replacement.Auxiliary E p k B z w β ∧
        PrimitivePair E (β/α) v w ∧
        (∀ i : B, ∀ g : North.GLoc i.val, (β/α) (North.loc i.val g) = 1) ∧
        Wins E χ q r U η b odd V (β/α) v w := by
  by_cases h : Nonempty (PairSchedule.Prior E χ q r U η b odd)
  · apply ((Packet.choose h).frequently_success A hi wit hV hk).mono
    rintro w ⟨ne,sp,β,hb,read⟩
    exact ⟨ne,sp,β,hb,Packet.primitive A hb ne,Packet.fixed A hb,fun _ => read⟩
  · apply ((frequently_auxiliary_at E p k odd hi B z n hk).and_eventually
      (eventually_cofinite_ne v)).mono
    rintro w ⟨⟨sp,β,hb⟩,ne⟩
    exact ⟨ne.symm,sp,β,hb,Packet.primitive A hb ne.symm,Packet.fixed A hb,
      fun h' => (h h').elim⟩

#print axioms frequently_wins

end PairSchedule
end ECPoints.Conductor.HaarFinite
