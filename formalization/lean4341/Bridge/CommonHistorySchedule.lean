import Bridge.CommonHistorySupport
import Bridge.HaarFinitePrefixBasic

/-!
# Common old recordings for the scheduled prime-power tests
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate

variable {p : Nat.Primes} {k j l d : ℕ} {Γ I : Type} [Group Γ]
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (V : ResidualMatrix p d)
    (ψ : I → Additive Γ →+ Fin (p.val ^ (k + 1))) (r : Fin j × Fin l → ℕ)

open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)

namespace PairSchedule

variable [Fintype I] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    {place} (C : PairSchedule E δ place) (S : SwitchSource E χ δ)
    (aux : S.Auxiliary)
    (K : Coef.Model p.val (p.val ^ (k + 1)))

attribute [local instance] arrayStar
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
local notation "Q" => C.step r q S aux
local notation "B" => C.retained r q S aux
local notation "T" => Set.range (previous place r q)
local notation "R" => OldRing p r q
local notation "J" => oldArrayTest place q V S.changeBy r
local notation "A" => Higher.matrix E p k S.prime S.good K S.baseline


open CommonHistory
open scoped Topology
attribute [local instance] ReadRing.finite ReadRing.module_finite

variable (odd : 2 < p.val)

abbrev priorResidue (p : Nat.Primes) : OldRing p r q →ₐ[ZMod p.val] ZMod p.val :=
  augmentation (ZMod p.val) (↥(earlier r q)) (j-1)

local notation "σ₀" => priorResidue q r p
local notation "D" => S.fieldInput aux
local notation "θ" => priorWeight q r p k (δ ∘ previous place r q)
local notation "α" => CommonHistory.tests E p k (decode p k χ)
local notation "ch" => dual_char p (OldRing p r q)
local notation "neg₀" => oldArrayTest_neg place q V S.changeBy r
local notation "off" => oldArrayTest_absent place q V S.changeBy r
local notation "ok" => C.supported r q S aux (JetTest.t (J)) (off)
local notation "nil" => JetTest.nil (J) (σ₀)
local notation "wt" => schedule_weight q V r S aux

abbrev commonSource : Source E p (B).support (α) (θ) :=
  (Q).history_source K (σ₀) (J).t (J).sq (ch) (neg₀) (ok) odd (nil) (θ) (wt)

local notation "W" => C.commonSource q V r S aux K odd

theorem has_directions :
    ∃ L : (W).Directions (T), ∀ i : (T), ∀ g : North.GQ,
      L.δ i (.ofMul (π (B).support g)) =
        fieldReduction p k (decode p k (δ i.val) (.ofMul g)) := by
  obtain ⟨f,hf,eq⟩ := C.earlier_fields r q S aux
  let H := (Q).directions K (σ₀) (J).t (J).sq (ch) (neg₀) (ok) (T) (off) f hf eq
  refine ⟨(Q).history_directions K (σ₀) (J).t (J).sq (ch) (neg₀) (ok) odd (nil)
    (θ) (wt) H, ?_⟩
  intro i g
  exact (eq i g).trans (congrArg (fieldReduction p k)
    (SwitchSource.value_apply id S.changeBy i.val (δ := δ) (S.actual i.val) g))


def commonDirections : (W).Directions (T) := (C.has_directions q V r S aux K odd).choose

theorem direction_at (i : T) (g : North.GQ) :
    (C.commonDirections q V r S aux K odd).δ i (.ofMul (π (B).support g)) =
      fieldReduction p k (decode p k (δ i.val) (.ofMul g)) :=
  (C.has_directions q V r S aux K odd).choose_spec i g

end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.commonSource
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.has_directions
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.direction_at
