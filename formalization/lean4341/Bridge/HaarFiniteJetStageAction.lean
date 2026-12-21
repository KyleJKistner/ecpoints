import Bridge.HaarFiniteJetStageDiagram

/-!
# Old prefix action with the actual prime-power residual diagram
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
local notation "J" => Q.sites
local notation "θ" => SwitchInput.characterOn E p (D) u sq ch supp

def prefixAction : Prefix.Action point (J).stage (Q.restricted K) σ where
  α := B.oldAction
  proj := Q.old_projection
  β := Prefix.extend B.oldAction (θ)
  lc := Prefix.lc _ _ (Excision.restrict point (J).stage.marks (J).marks (J).stage.keep
    (Q.restricted K) Q.old_projection).act (SwitchInput.characterOn_lc E p (D) u sq ch supp)
  fix v := by
    by_cases h : Quiet E p v.val
    · right
      exact (Constants.restrict_silent point (J).stage.marks (J).marks (J).stage.keep
        (Q.restricted K) Q.old_projection v).mpr (Q.silent K (old (J).stage.keep v) h)
    · left
      intro g x
      have hq := (D).fixed (old Q.keep (old (J).stage.keep v)) h g
      exact Prefix.unchanged B.oldAction (θ) _
        (SwitchInput.characterOn_local E p (D) u sq ch supp v.val g hq) x
  red := Prefix.reduction _ σ _ (SwitchInput.characterOn_residue E p (D) u sq ch supp σ)
  sim := Prefix.sim B.oldAction (θ) (action_det E p _ B.prime)
    (SwitchInput.characterOn_unitary E p (D) u sq ch supp neg)

private theorem matrix_of_frame {L Γ : Type} [CommRing L] [Group Γ]
    (a : Γ →* Matrix Two Two L) (f : L →+* ZMod p.val) (g : Γ) :
    LinearMap.toMatrix' (Frame.action a f g) = (a g).map f := by
  have eq : Frame.action a f g = Matrix.toLin' ((a g).map f) := by
    apply LinearMap.ext
    intro x
    funext j
    change ((1 : ZMod p.val) • (((a g).map f) *ᵥ x)) j = (((a g).map f) *ᵥ x) j
    rw [one_smul]
  rw [eq, LinearMap.toMatrix'_toLin']

local notation "A" => Higher.matrix E p k S.prime S.good K S.baseline

theorem prefixAction_apply (ord : ((p.val ^ (k + 1) : ℕ) : R[ε]) = 0)
    (g : GKS (supQ S.sites)) (x : Two → R) :
    (Q.prefixAction K σ u sq ch neg supp).β (project B.keep g) x =
      («prefix» u sq ord (ν S.changeBy g)).fst •
        (((A) g).map ((algebraMap (ZMod p.val) R).comp K.C.ρ) *ᵥ x) := by
  have he : (θ) (project B.keep g) = («prefix» u sq ord (ν S.changeBy g)).fst :=
    (SwitchInput.characterOn_apply E p (D) u sq ch supp B.keep g).trans
      (congrArg TrivSqZeroExt.fst (fieldPrefix_eq
        ((algebraMap R R[ε]).comp (algebraMap (ZMod p.val) R)) u sq ch ord S.changeBy g))
  change Prefix.extend B.oldAction (θ) (project B.keep g) x = _
  rw [Prefix.apply, he, old_value K B g, matrix_of_frame]
  rfl

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair

#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.prefixAction
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.prefixAction_apply
