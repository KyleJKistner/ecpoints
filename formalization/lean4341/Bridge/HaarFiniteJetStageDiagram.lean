import Bridge.HaarFiniteJetOldWitness
import Bridge.HaarFiniteJetFieldInput
import Bridge.NorthPrefixAction
import Bridge.PowerPositive

/-!
# The residual diagram on a retained pair of a prime-power source

At the first excision the new pair remains in the diagram. The
second excision projects the action to the retained support. The
diagram at both stages uses the higher-power local conditions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.RetainedSites.Pair

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Global.Prime
open ECPoints.Global.Prime.Excision
open Selmer Selmer.Primitive Selmer.ContinuousFibre Selmer.SwitchRing
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I : Type}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    {S : SwitchSource E χ δ} {B : RetainedSites S} (Q : B.Pair)
    (K : Coef.Model p.val (p.val ^ (k+1)))

local notation "A" => Higher.matrix E p k S.prime S.good K S.baseline
local notation "G" => Higher.diagram E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
local notation "J" => Q.sites

abbrev stageAction :=
  NorthBridge.action E p (allowed_good E p ((J).keep (J).hp) Q.good)

theorem residual_project :
    Frame.action (A) K.C.ρ = Q.stageAction.comp (project Q.keep) :=
  (Higher.residual E p k S.prime S.good K S.baseline).trans
    (SwitchInput.action_project E p Q.keep _ _)

abbrev restricted :
    Diagram (Prime.sites point (J).marks) Q.stageAction (𝓝) (fun _ => 𝓝) :=
  Excision.restrict point (J).marks S.marks Q.keep (G) (Q.residual_project K)

theorem old_projection :
    Q.stageAction = B.oldAction.comp (project (J).stage.keep) :=
  SwitchInput.action_project E p (J).stage.keep _ _

theorem old_value (B : RetainedSites S) (g : GKS (supQ S.sites)) :
    B.oldAction (project B.keep g) = Frame.action (A) K.C.ρ g :=
  (DFunLike.congr_fun ((Higher.residual E p k S.prime S.good K S.baseline).trans
    (SwitchInput.action_project E p B.keep (allowed_good E p B.prime B.good) _)) g).symm

theorem silent (v : (J).enlarged) (h : Quiet E p v.val) :
    (Q.restricted K).pos v = Positive.silent _ _ :=
  (Constants.restrict_silent point (J).marks S.marks Q.keep (G) (Q.residual_project K) v).mpr
    (Higher.quiet_residual E p k S.prime S.good K S.baseline S.lc S.marks S.quiet (old Q.keep v) h)

theorem omitted_silent (v : S.sites) (hv : v.val ∉ (J).enlarged) :
    (G).pos v = Positive.silent _ _ :=
  Higher.quiet_residual E p k S.prime S.good K S.baseline S.lc S.marks S.quiet v
    (Q.omitted _ v.property hv)

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair

#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.restricted
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.old_value
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.silent
