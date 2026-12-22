import Bridge.CommonHistoryPhysical

/-!
# Explicit simultaneous bounds before selecting a prefix or trial multiplicity
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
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


/-- A fixed bound independent of the ranks used to label trial positions,
the number of failed draws, and the old support. -/
def recordCap (p : Nat.Primes) (j l m : ℕ) : ℕ :=
  1 + ∑ t ∈ Finset.range (m+1), ∑ P : Finset (Fin j × Fin l),
    Nat.card (History.LinearGroup p) * p.val ^ P.card *
      Nat.card (ReadRing.Prior (ZMod p.val) (j-1) P) ^ (2*t + t^2)

/-- Upper bound across all tested conductors p^(k+1), k ≤ n < g. -/
def fieldCap (p : Nat.Primes) (g d₀ : ℕ) := 2 + p.val ^ g * d₀ * p.val ^ g

theorem fieldCap_ge (p : Nat.Primes) (g d₀ : ℕ) : 2 ≤ fieldCap p g d₀ :=
  Nat.le_add_right _ _

theorem modeCap_le {k n g u v : ℕ} (hn : n < g) (hk : k ≤ n) (h : u ≤ v) :
    Packet.modeCap p n k u ≤ fieldCap p g v := by
  unfold Packet.modeCap fieldCap
  exact Nat.le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul ((Nat.totient_le _).trans (Nat.pow_le_pow_right p.property.pos hn)) h)
    (Nat.pow_le_pow_right p.property.pos (Nat.le_trans (Nat.succ_le_succ hk) hn)))
    (Nat.le_add_left _ _)


namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)


theorem record_cap {m : ℕ} (hd : d ≤ m) : Nat.card a.record.Q ≤ recordCap p j l m := by
  unfold recordCap
  apply a.observation_degree.trans
  apply le_trans _ (Nat.le_add_left _ _)
  let f (t : ℕ) (P : Finset (Fin j × Fin l)) :=
    Nat.card (History.LinearGroup p) * p.val ^ P.card *
      Nat.card (ReadRing.Prior (ZMod p.val) (j-1) P) ^ (2*t + t^2)
  have hi : f d (earlier r q) ≤ ∑ P, f d P :=
    Finset.single_le_sum (f := f d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact hi.trans (Finset.single_le_sum (f := fun t => ∑ P, f t P)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)))

#print axioms record_cap
#print axioms modeCap_le

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
