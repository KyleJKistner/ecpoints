import Bridge.PowerPairSupport
import Bridge.CommonHistoryScreen

/-!
# The next switch packet uses only exposed conductor factors

The screen predicate for the prefix is determined by the baseline
and the right primes already revealed. The next interval, successful
positions, spare left prime and packet may all depend on those data.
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


namespace Packet

open ECPoints.Exclusion ECPoints.PowerLocal
open ECPoints.Statement
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open FrobeniusAverage Filter

variable {E χ place q r U η b odd} {X : ℝ}
    {G : Type} [CommGroup G] [Fintype G] {D : ℕ}
    {W : RationalLaw D} {S : Finset Nat.Primes} {hD : 2 ≤ D} {g : ℕ}

theorem next_endpoint (a : Packet E χ place q r U η b odd)
    (x : ↥(MarkedSpace G X)) (R B : Finset Nat.Primes)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (hG : IsPGroup p.val G)
    (he : χ = ℓ.comp x.val.val)
    (hb : ∀ v, IsBadPrime E p v → v ∈ S)
    (hB : ∀ v ∈ B, v ∈ S ∨ v.val ∣ kwConductor (fixedField x.val))
    (hU : ∀ v ∈ U, v ∈ S ∨ v.val ∣ kwConductor (fixedField x.val) ∨ v ∈ R)
    (hx : screened W S hD g E p X)
    (safe : Pair.clear (W.family S hD) Limits.threshold X (Pair.charge x R))
    {n : ℕ} (hn : n < g) (hd : modeCap p n k (Nat.card a.record.Q) ≤ D)
    {t : ℝ} (ht : Selected.lower X ≤ t) (hk : k ≤ n) :
    a.endpoint n B t (W.error t) := by
  have hp : 3 ≤ p.val := odd
  have before : ∀ v ∈ priorSupport E χ ∅ U, v ∈ S ∨ v.val ∣ Pair.charge x R := by
    rw [he]
    exact Pair.earlier p hp hG x ℓ E S R U hb hU
  apply a.screened_endpoint n W S hD g B hx hn (hb p (Or.inl rfl)) hd
    safe.1 safe.2.1 safe.2.2 _ before ht hk
  exact fun v hv => (hB v hv).imp_right (fun h => Pair.covers p hp hG x R v (.inl h))

#print axioms next_endpoint

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
