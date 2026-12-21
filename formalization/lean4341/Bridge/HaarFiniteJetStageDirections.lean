import Bridge.HaarFiniteJetStageAction
import Bridge.NorthHistoryDirections

/-!
# Direction data for the old history quotient at prime-power level
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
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

def directions (T : Set I) (off : ∀ i, i ∉ T → (u i).fst = 0)
    (ψ : T → Additive (GKS (supQ B.support)) →+ Fin p.val)
    (lc : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
    (pass : ∀ i : T, ∀ g : North.GQ,
      ψ i (.ofMul (π B.support g)) = (D).ψ i.val (.ofMul (π S.sites g))) :
    Prefix.Action.Directions (A) T where
  ψ := ψ
  lc := lc
  det := action_det E p (allowed_good E p B.prime B.good) B.prime
  acts := by
    intro g h he
    have hα := History.head_action B.oldAction ψ he
    have hθ := SwitchInput.weight_old E p (D) u sq ch T off supp ψ pass g h
      (History.head_characters B.oldAction ψ he)
    apply LinearMap.ext
    intro x
    exact congrArg₂ (fun (a : R) (M : Module.End (ZMod p.val) (Leaf p)) =>
      a • ((LinearMap.toMatrix' M).map (algebraMap (ZMod p.val) R) *ᵥ x)) hθ hα

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair

#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.directions
