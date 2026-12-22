import Bridge.CommonHistoryRationalCost
import Bridge.CommonHistoryAllSlots
import Bridge.CommonHistoryIdealBudget

/-!
# Screening every recorded test by prime ideals in fixed fields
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

open ECPoints.Exclusion ECPoints.PowerLocal ECPoints.Exclusion.PrimeIdeals
open Filter NumberField

variable {D : ℕ} (W : IdealLaw D) (S : Finset Nat.Primes)
    (hD : 2 ≤ D) (g d₀ : ℕ) (C : ℝ)

structure IdealReady (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (X : ℝ) : Prop where
  screened : ∀ n < g, ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X ^ 2 →
    ¬Exclusion.hit (W.family S hD) (Limits.threshold X) P →
    ∀ t : ℝ, Selected.lower X ≤ t →
    ∀ K : IntermediateField ℚ QB, ∀ [NumberField K] [IsGalois ℚ K],
      finrank ℚ K ≤ D →
      (∀ J : IntermediateField ℚ QB, J ≤ K → finrank ℚ J = 2 →
        J ≤ Kummer.linearField E p n) →
      (∀ J : IntermediateField ℚ QB, ∀ [NumberField J], J ≤ K →
        Discriminant.radical S J ∣ P ∧
        (discr J).natAbs ≤ RationalLaw.supportBound D S * (Discriminant.radical S J)^D) →
      RationalError K t (W.error S t)
  fits : W.Fits S p g d₀ (TrialBudget.charge S) C X
  large : 1 ≤ Real.log X

theorem ideal_ready (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :
    ∀ᶠ X : ℝ in atTop, IdealReady W S hD g d₀ C E p X := by
  have fin (m : ℕ) : NumberField (Kummer.linearField E p m) := by
    let _ := (cut_galois _ (joint_lc E p _ (level_lc p m))).1
    exact NumberField.of_module_finite ℚ _
  have gal (m : ℕ) : IsGalois ℚ (Kummer.linearField E p m) :=
    (cut_galois _ (joint_lc E p _ (level_lc p m))).2
  filter_upwards [W.uniform S hD (Kummer.linearField E p) fin gal g,
    W.fits S p g d₀ (C := C) (TrialBudget.charge_pos S),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hx ht hl
  exact ⟨hx,ht,hl⟩

variable {W S hD g d₀ C}
theorem ideal_endpoint {X : ℝ} (ready : IdealReady W S hD g d₀ C E p X) (hn : n < g)
    (hp : p ∈ S) (hd : modeCap p n k (Nat.card a.record.Q) ≤ D)
    {P : ℕ} (safe : Exclusion.Pair.clear (W.family S hD) Limits.threshold X P)
    (B : Finset Nat.Primes) (hB : ∀ v ∈ B, v ∈ S ∨ v.val ∣ P)
    (hU : ∀ v ∈ priorSupport E χ ∅ U, v ∈ S ∨ v.val ∣ P)
    {t : ℝ} (ht : Selected.lower X ≤ t) (hk : k ≤ n) :
    a.rational_endpoint n B t (W.error S t) := by
  intro u _ _
  apply ready.screened n hn P safe.1 safe.2.1 safe.2.2 t ht _
    ((a.mode_degree n B u hk).trans hd)
  · intro J le hj
    exact a.mode_descent n B u hk le (by
      rw [hj]
      exact Nat.not_dvd_of_pos_of_lt (by decide) odd)
  · intro J _ le
    exact a.mode_support n B u S hp hd hB hU hk le

#print axioms ideal_ready
#print axioms ideal_endpoint

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
