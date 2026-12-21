import Bridge.CommonHistoryCutFields
import Bridge.CommonHistorySchedule

/-!
# Degree-controlled recording without the ambient auxiliary primes
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

variable {p : Nat.Primes} {k j l d : ℕ} {Γ I : Type} [Group Γ]
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (V : ResidualMatrix p d)
    (ψ : I → Additive Γ →+ Fin (p.val ^ (k + 1))) (r : Fin j × Fin l → ℕ)

open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)

namespace PairSchedule

variable [Fintype I] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    {place} (C : PairSchedule E δ place) (S : SwitchSource E χ δ)
    (aux : S.Auxiliary) (P : (C.step r q S aux).Cut)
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

local notation "σ₀" => priorResidue q r p
local notation "D" => S.fieldInput aux
local notation "θ" => priorWeight q r p k (δ ∘ previous place r q)
local notation "α" => CommonHistory.tests E p k (decode p k χ)
local notation "ch" => dual_char p (OldRing p r q)
local notation "neg₀" => oldArrayTest_neg place q V S.changeBy r
local notation "off" => oldArrayTest_absent place q V S.changeBy r
local notation "ok" => C.cut_supported r q S aux P (JetTest.t (J)) (off)
local notation "nil" => JetTest.nil (J) (σ₀)
local notation "wt" => schedule_weight q V r S aux

abbrev cutSource : Source E p P.support (α) (θ) :=
  P.history_source K (σ₀) (J).t (J).sq (ch) (neg₀) (ok) odd (nil) (θ) (wt)

local notation "W" => C.cutSource q V r S aux P K odd

theorem cut_has_directions :
    ∃ L : (W).Directions (T), ∀ i : (T), ∀ g : North.GQ,
      L.δ i (.ofMul (π P.support g)) =
        fieldReduction p k (decode p k (δ i.val) (.ofMul g)) := by
  obtain ⟨f,hf,eq⟩ := C.cut_fields r q S aux P
  let H := P.directions K (σ₀) (J).t (J).sq (ch) (neg₀) (ok) (T) (off) f hf eq
  refine ⟨P.history_directions K (σ₀) (J).t (J).sq (ch) (neg₀) (ok) odd (nil)
    (θ) (wt) H, ?_⟩
  intro i g
  exact (eq i g).trans (congrArg (fieldReduction p k)
    (SwitchSource.value_apply id S.changeBy i.val (δ := δ) (S.actual i.val) g))


def cutDirections : (W).Directions (T) := (C.cut_has_directions q V r S aux P K odd).choose

theorem cut_direction_at (i : T) (g : North.GQ) :
    (C.cutDirections q V r S aux P K odd).δ i (.ofMul (π P.support g)) =
      fieldReduction p k (decode p k (δ i.val) (.ofMul g)) :=
  (C.cut_has_directions q V r S aux P K odd).choose_spec i g

local notation "L" => C.cutDirections q V r S aux P K odd
local notation "U" => JetSites.old (RetainedSites.Pair.Cut.sites P)

abbrev CutLift (b : Fin d → residualH1 E p) := (W).Lift (σ₀) b

variable {b : Fin d → residualH1 E p}
  (x : C.CutLift q V r S aux P K odd b)

abbrev cutRecording := (W).recording (L) odd x.x (U)
abbrev cutField := (W).sampling (L) odd x.x (U)

local notation "m" => C.cutRecording q V r S aux P K odd x
local notation "F" => C.cutField q V r S aux P K odd x

theorem cut_ready :
    Finite (m).Q ∧ LC₁ (𝓝) (m).π ∧ (m).descend.Symmetric := by
  refine ⟨(W).recorded_finite (L) odd x.x (U), (W).recorded_lc (L) odd x.x (U), ?_⟩
  exact Recording.preserves_symmetry _
    (P.common_ready K (σ₀) (J).t (J).sq (ch) (neg₀) (ok) odd (nil) (θ) (wt) (W) x).1

open Module

theorem cut_degree :
    finrank ℚ (F).K ≤ Nat.card (History.LinearGroup p) * p.val ^ (earlier r q).card *
      Nat.card (R) ^ (2 * d + d ^ 2) := by
  have he : Function.Injective (previous place r q) := (previousPositions place q r).injective
  have h : Nat.card (T) = (earlier r q).card := by
    rw [← Nat.card_congr (Equiv.ofInjective _ he), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  exact (W).degree (L) odd x.x (U) |>.trans_eq
    (congrArg (fun a => Nat.card (History.LinearGroup p) * p.val ^ a *
      Nat.card (R) ^ (2 * d + d ^ 2)) h)

theorem cut_contains : (tateRoot p.val : ℂ) ∈ (F).K :=
  (W).contains (L) odd x.x (U)

theorem cut_field_unramified (v : Nat.Primes)
    (hv : v ∉ priorSupport E χ ∅ P.previous)
    (i : qbar →+* Qpbar v) (g : GQp v) (hg : g ∈ North.inertia v) :
    resQ i g ∈ GK (F).K :=
  (W).unramified (L) odd x.x (U) v
    (fun h => hv (P.support_eq ▸ h)) i g hg


theorem cut_captures (g h : North.GQ)
    (he : (m).π (π P.support g) = (m).π (π P.support h)) :
    Curve.residual E p g = Curve.residual E p h ∧
      ∀ i : (T), fieldReduction p k (decode p k (δ i.val) (.ofMul g)) =
        fieldReduction p k (decode p k (δ i.val) (.ofMul h)) := by
  obtain ⟨a,t⟩ := (W).capture (L) odd x.x (U) _ _ he
  refine ⟨(action_π E p (W).allowed g).symm.trans
    (a.trans (action_π E p (W).allowed h)),fun i => ?_⟩
  exact (C.cut_direction_at q V r S aux P K odd i g).symm.trans
    ((t i).trans (C.cut_direction_at q V r S aux P K odd i h))

end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_ready
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_degree
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_field_unramified
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_captures

#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cutSource
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_has_directions
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_direction_at
