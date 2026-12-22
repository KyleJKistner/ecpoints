import Bridge.CommonHistoryWindowCost
import Bridge.PowerLOSUniform

/-!
# One screened support controls every mode of every prefix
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

open ECPoints.Exclusion ECPoints.PowerLocal
open Filter NumberField

variable {D : ℕ} (W : RationalLaw D) (S : Finset Nat.Primes)
    (hD : 2 ≤ D) (g : ℕ)

def screened (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (X : ℝ) : Prop :=
  ∀ n < g, ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X ^ 2 →
    ¬Exclusion.hit (W.family S hD) (Limits.threshold X) P →
    ∀ t : ℝ, Selected.lower X ≤ t →
    ∀ K : IntermediateField ℚ QB, ∀ [NumberField K] [IsGalois ℚ K],
      finrank ℚ K ≤ D →
      (∀ J : IntermediateField ℚ QB, J ≤ K → finrank ℚ J = 2 →
        J ≤ Kummer.linearField E p n) →
      (∀ J : IntermediateField ℚ QB, ∀ [NumberField J], J ≤ K →
        Discriminant.radical S J ∣ P ∧
        (discr J).natAbs ≤ RationalLaw.supportBound D S * (Discriminant.radical S J)^D) →
      ∀ R : Gal(K/ℚ) → Prop, Stable R → PrimeError K R t (W.error t)

theorem eventually_screened (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :
    ∀ᶠ X : ℝ in atTop, screened W S hD g E p X := by
  apply RationalLaw.uniform W S hD (Kummer.linearField E p) _ _ g
  · intro m
    let _ := (cut_galois _ (joint_lc E p _ (level_lc p m))).1
    exact NumberField.of_module_finite ℚ _
  · intro m
    exact (cut_galois _ (joint_lc E p _ (level_lc p m))).2

variable (B : Finset Nat.Primes)
theorem screened_endpoint {X : ℝ} (hx : screened W S hD g E p X) (hn : n < g)
    (hp : p ∈ S) (hd : modeCap p n k (Nat.card a.record.Q) ≤ D)
    {P : ℕ} (pos : 0 < P) (cap : (P : ℝ) ≤ X ^ 2)
    (safe : ¬Exclusion.hit (W.family S hD) (Limits.threshold X) P)
    (hB : ∀ v ∈ B, v ∈ S ∨ v.val ∣ P)
    (hU : ∀ v ∈ priorSupport E χ ∅ U, v ∈ S ∨ v.val ∣ P)
    {t : ℝ} (ht : Selected.lower X ≤ t) (hk : k ≤ n) :
    a.endpoint n B t (W.error t) := by
  intro v _ _
  exact a.mode_errors n B v S hp hd hB hU hk (hx n hn P pos cap safe t ht)

#print axioms eventually_screened
#print axioms screened_endpoint

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
