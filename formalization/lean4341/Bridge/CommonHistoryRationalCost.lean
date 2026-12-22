import Bridge.CommonHistoryWindowCost
import Bridge.CommonHistoryGeneratorTarget
/-!
# Single window estimates from rational conjugacy errors only
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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

open ECPoints.Exclusion.PrimeIdeals

def rational_endpoint (t e : ℝ) : Prop :=
  ∀ v : Nat.Primes → ℕ, ∀ [NumberField (Mode.field p (k+1) B v (M₀))]
    [IsGalois ℚ (Mode.field p (k+1) B v (M₀))],
    ∀ P : Gal((Mode.field p (k+1) B v (M₀))/ℚ) → Prop, Stable P → Generators P →
    PrimeError (Mode.field p (k+1) B v (M₀)) P t e

variable (hl : a.rational_endpoint n B x e₁) (hr : a.rational_endpoint n B y e₂)
include sec hp hb hu hxy hl hr in
theorem rational_event_error
    (P : (V₀).range → Prop)
    (f : a.record.Q → Prop)
    (conj : ∀ g h, f (a.relativeObs n (h⁻¹*g*h)) ↔ f (a.relativeObs n g))
    (pow : ∀ (g h : BaseGal p n) (δ : North.GQ) (i m : ℕ),
      (level p n δ).val = (i : ZMod (p.val ^ (n+1))) →
      h.val = δ⁻¹*g.val^i*δ → (a.relativeObs n g ^ i) ^ m = a.relativeObs n g →
      (f (a.relativeObs n h) ↔ f (a.relativeObs n g)))
    (eq : P = fun t => f t.val.1 ∧ t.val.2 = z) :
    |((Y₀ P).card:ℝ) - (primeMass y - primeMass x)*portionOf P| ≤
      windowError p n avoid e₁ e₂ := by
  let _ := a.observed_number n
  let _ := a.observed_galois n
  let _ : Finite a.record.Q := a.ready.1
  have unram (v : Nat.Primes) (hv : v ∉ avoid) : Unram (M₀) v :=
    a.observed_unram n (fun h => hv (hu v h)) (fun h => hv (h.symm ▸ hp))
  rw [eq]
  exact rational_count_error p n (k+1) (Nat.succ_le_succ hk) B (M₀) (a.contains_base n)
    (a.relativeObs n) (a.cutoff n) f conj pow z rep sec avoid hp hb unram hxy hl hr


include sec hp hb hu hxy hl hr in
theorem rational_trials_error :
    |((a.trials n B hk z rep avoid x y).card:ℝ) -
      (primeMass y - primeMass x)*portionOf (a.condition Ψ z)| ≤
      windowError p n avoid e₁ e₂ :=
  a.rational_event_error n B hk z rep sec avoid hp hb hu hxy hl hr
    (a.condition Ψ z) a.seen (a.seen_class n) (a.seen_generators n) rfl

include sec hp hb hu hxy hl hr in
theorem rational_winning_error (Z : Matrix (Fin d) (Fin d) R₀) :
    |((a.winning n B hk z rep avoid Z x y).card:ℝ) -
      (primeMass y - primeMass x)*portionOf (a.success Ψ z Z)| ≤
      windowError p n avoid e₁ e₂ :=
  a.rational_event_error n B hk z rep sec avoid hp hb hu hxy hl hr
    (a.success Ψ z Z) (a.target Z) (a.target_class n Z) (a.target_generators n Z)
      (a.target_event n Ψ z Z)


#print axioms rational_winning_error

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
