import Bridge.CommonHistoryShort
import Bridge.CommonHistoryResidual
import Bridge.CommonHistoryField
import Bridge.HaarFiniteJetStageDirections

/-!
# The actual retained pair supplies a short source over its old support
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8500
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.RetainedSites.Pair

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Global.Prime
open ECPoints.Global.Prime.Excision
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.ResidualRows
open Selmer.SwitchRing.Frame (form)
open Selmer Selmer.Primitive Selmer.ContinuousFibre Selmer.SwitchRing
open Selmer.SwitchRing.Frame (Two)
open Selmer.SwitchRing.Frame.Arithmetic DualNumber TrivSqZeroExt Matrix
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I : Type} [Fintype I]
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    {S : SwitchSource E χ δ} {B : RetainedSites S} (Q : B.Pair)
    (K : Coef.Model p.val (p.val ^ (k+1)))
    {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p.val) R]
    (σ : R →ₐ[ZMod p.val] ZMod p.val)
    (u : I → R[ε]) (sq : ∀ i, u i ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
    (neg : ∀ i, star (u i).fst = -(u i).fst)
    (supp : SwitchInput.Supported E p (S.fieldInput B.aux) u B.support)

local notation "D" => S.fieldInput B.aux

local notation "A" => Q.prefixAction K σ u sq ch neg supp


local notation "J" => Q.sites
local notation "G" => Higher.diagram E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
local notation "α" => CommonHistory.tests E p k (decode p k χ)

theorem history_short :
    Constants.Short (Q.restricted K) (form (ZMod p)) (character ((J).keep (J).hp)) := by
  have hs := Higher.chart_short E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
    S.changeBy S.cont S.fixed Nat.one_pos (fun _ h => h)
  exact Constants.restrict_short point (J).marks S.marks Q.keep (G) (Q.residual_project K)
    (project_char Q.keep ((J).keep (J).hp)).symm hs

theorem history_images (odd : 2 < p.val) (v : B.support) :
    realizesAt E p B.marks (α) (A).base v := by
  have h := CommonHistory.test E p k (decode p k χ) S.baseline S.original S.prime
    S.good K S.lc S.marks S.quiet odd (fun _ h => h)
  have j := AbsoluteFrame.restrict_test E p (J).marks S.marks Q.keep (α) (G)
    (Q.residual_project K) h
  exact AbsoluteFrame.restrict_test E p B.marks (J).marks (J).stage.keep (α)
    (Q.restricted K) Q.old_projection j v

theorem history_action (g : North.GQ) :
    (A).β (π B.support g) =
      Prefix.extend (Curve.residual E p) (SwitchInput.rawWeight E p (D) u sq ch) g := by
  have ha : B.oldAction (π B.support g) = Curve.residual E p g :=
    action_π E p (allowed_good E p B.prime B.good) g
  have he : SwitchInput.characterOn E p (D) u sq ch supp (π B.support g) =
      SwitchInput.rawWeight E p (D) u sq ch g := by
    rw [SwitchInput.characterOn,factor_π]
  apply LinearMap.ext
  intro x
  change Prefix.extend B.oldAction (SwitchInput.characterOn E p (D) u sq ch supp) _ x = _
  rw [Prefix.apply,Prefix.apply,ha,he]


variable (odd : 2 < p.val) [Finite R] {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (ψ : North.GQ →* R) (hψ : SwitchInput.rawWeight E p (S.fieldInput B.aux) u sq ch = ψ)

def history_source : CommonHistory.Source E p B.support (α) ψ where
  marks := B.marks
  hp := B.prime
  allowed := allowed_good E p B.prime B.good
  F := (A).base
  short := (Constants.restrict_short point B.marks (J).marks (J).stage.keep (Q.restricted K)
    Q.old_projection (project_char (J).stage.keep B.prime).symm (Q.history_short K)).second
  images := Q.history_images K σ u sq ch neg supp odd
  β := (A).β
  old g := (Q.history_action K σ u sq ch neg supp g).trans
    (congrArg (fun w => Prefix.extend (Curve.residual E p) w g) hψ)
  lc := (A).lc
  fixed := (A).fix
  data := (A).continuous_data nil (Q.history_short K)

local notation "C" => Q.history_source K σ u sq ch neg supp odd nil ψ hψ

def history_directions {T : Type} (L : Prefix.Action.Directions (A) T) :
    (C).Directions T where
  δ := L.ψ
  lc := L.lc
  acts := L.acts

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.history_source
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.history_directions
