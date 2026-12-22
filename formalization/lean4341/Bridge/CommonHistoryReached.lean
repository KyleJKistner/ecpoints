import Bridge.CommonHistorySieve
import Bridge.PowerPairPacket

/-!
# Uniform trial success on every reached, screened right slot
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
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

variable (B : Finset Nat.Primes) (hk : k ≤ n)
    (z : Kummer.Labels B (p.val ^ (k+1)))
    (rep : (ZMod (p.val ^ (n+1)))ˣ → North.GQ)
    (sec : ∀ u, level p n (rep u) = u)
    (avoid : Finset Nat.Primes) (hp : p ∈ avoid) (hb : B ⊆ avoid)
    (hu : ∀ v ∈ priorSupport E χ ∅ U, v ∈ avoid)
    {x y e₁ e₂ : ℝ} (hxy : x ≤ y)

local notation "Ψ" => Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B
local notation "V₀" => observations a Ψ
local notation "Y₀" => FrobeniusAverage.marks (window x y avoid) Frob
    (BaseGal p n) rep (MonoidHom.rangeRestrict V₀)

open ECPoints.Exclusion ECPoints.PowerLocal
open Filter NumberField

open ECPoints.Statement

variable {G : Type} [CommGroup G] [Fintype G] {D : ℕ} {W : RationalLaw D}
    {S : Finset Nat.Primes} {hD : 2 ≤ D} {g d₀ : ℕ} {c X : ℝ}

def exposed (S : Finset Nat.Primes) (m : ↥(MarkedSpace G X)) (R : Finset Nat.Primes) :=
  S ∪ (Pair.charge m R).primeFactors.subtype Nat.Prime

theorem mem_exposed (m : ↥(MarkedSpace G X)) (R : Finset Nat.Primes)
    (pos : 0 < Pair.charge m R) (v : Nat.Primes) :
    v ∈ exposed S m R ↔ v ∈ S ∨ v.val ∣ Pair.charge m R := by
  unfold exposed
  apply Finset.mem_union.trans
  apply or_congr Iff.rfl
  apply Finset.mem_subtype.trans
  rw [Nat.mem_primeFactors]
  simp [v.property,pos.ne']

local notation "H" => Intervals.a
local notation "J₀" => Intervals.b

include sec in
theorem reached (m : ↥(MarkedSpace G X)) (R : Finset Nat.Primes)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (hG : IsPGroup p.val G)
    (he : χ = ℓ.comp m.val.val)
    (bad : ∀ v, IsBadPrime E p v → v ∈ S)
    (hB : ∀ v ∈ B, v ∈ S ∨ v.val ∣ kwConductor (ECPoints.Statement.fixedField m.val))
    (hU : ∀ v ∈ U, v ∈ S ∨ v.val ∣ kwConductor (ECPoints.Statement.fixedField m.val) ∨ v ∈ R)
    (ready : IntervalReady W S hD g d₀ c E p X)
    (safe : Pair.clear (W.family S hD) Limits.threshold X (Pair.charge m R))
    (hn : n < g) (hcap : modeCap p n k (Nat.card a.record.Q) ≤ D)
    {i : ℕ} (enough : Tame.Thin.enough X i)
    (small : (B.card:ℝ) ≤ Real.log (Real.log X) ^ 2 + c)
    (base : Finset Nat.Primes) (old : base ⊆ exposed S m R)
    (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {Z : Matrix (Fin d) (Fin d) R₀} (hz : Zᴴ = Z)
    (hd : Nat.card a.record.Q ≤ d₀) :
    0 < ((a.winning n B hk z rep (exposed S m R) Z (H X i) (J₀ X i)).card:ℝ) ∧
      ((a.trials n B hk z rep base (H X i) (J₀ X i)).card:ℝ) ≤
        2*(d₀:ℝ)*((a.winning n B hk z rep (exposed S m R) Z (H X i) (J₀ X i)).card:ℝ) := by


  have hp : p ∈ S := bad p (Or.inl rfl)
  have mem (v : Nat.Primes) :
      v ∈ exposed S m R ↔ v ∈ S ∨ v.val ∣ Pair.charge m R :=
    mem_exposed m R safe.1 v
  have before : ∀ v ∈ priorSupport E χ ∅ U, v ∈ S ∨ v.val ∣ Pair.charge m R := by
    rw [he]
    exact Pair.earlier p odd hG m ℓ E S R U bad hU
  have labels : B ⊆ exposed S m R := by
    intro v hv
    exact (mem _).mpr ((hB v hv).imp_right (fun h => Pair.covers p odd hG m R v (.inl h)))
  exact a.uniform_margin n B hk z rep sec (exposed S m R) ((mem _).mpr (.inl hp))
    labels (fun v hv => (mem _).mpr (before v hv)) W S hD g d₀ c ready hn hp hcap
    safe.1 safe.2.1 safe.2.2 (fun v hv => (mem v).mp hv)
    enough small base old hi wit hz hd

#print axioms reached

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
