import Bridge.CommonHistoryChoices

/-!
# The actual residual diagram after dropping both auxiliary labels

This specializes the restriction argument of HaarFiniteJetStageDiagram
to a smaller retained set. The original source may still use its own
auxiliary labels to construct its full arithmetic diagram.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut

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
    {S : SwitchSource E χ δ} {B : RetainedSites S} {Q : B.Pair} (P : Q.Cut)
    (K : Coef.Model p.val (p.val ^ (k+1)))

local notation "A" => Higher.matrix E p k S.prime S.good K S.baseline
local notation "G" => Higher.diagram E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
local notation "J" => P.sites

abbrev oldAction := NorthBridge.action E p (allowed_good E p P.prime P.oldGood)

abbrev stageAction :=
  NorthBridge.action E p (allowed_good E p ((J).keep (J).hp) P.good)

theorem residual_project :
    Frame.action (A) K.C.ρ = P.stageAction.comp (project P.keep) :=
  (Higher.residual E p k S.prime S.good K S.baseline).trans
    (SwitchInput.action_project E p P.keep _ _)

abbrev restricted :
    Diagram (Prime.sites point (J).marks) P.stageAction (𝓝) (fun _ => 𝓝) :=
  Excision.restrict point (J).marks S.marks P.keep (G) (P.residual_project K)

theorem old_projection :
    P.stageAction = P.oldAction.comp (project (J).stage.keep) :=
  SwitchInput.action_project E p (J).stage.keep _ _

theorem old_value (g : GKS (supQ S.sites)) :
    P.oldAction (project P.sub g) = Frame.action (A) K.C.ρ g :=
  (DFunLike.congr_fun ((Higher.residual E p k S.prime S.good K S.baseline).trans
    (SwitchInput.action_project E p P.sub (allowed_good E p P.prime P.oldGood) _)) g).symm

theorem diagram_silent (v : (J).enlarged) (h : Quiet E p v.val) :
    (P.restricted K).pos v = Positive.silent _ _ :=
  (Constants.restrict_silent point (J).marks S.marks P.keep (G) (P.residual_project K) v).mpr
    (Higher.quiet_residual E p k S.prime S.good K S.baseline S.lc S.marks S.quiet (old P.keep v) h)

theorem omitted_silent (v : S.sites) (hv : v.val ∉ (J).enlarged) :
    (G).pos v = Positive.silent _ _ :=
  Higher.quiet_residual E p k S.prime S.good K S.baseline S.lc S.marks S.quiet v
    (P.omitted _ v.property hv)

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut

#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.restricted
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.old_value
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.diagram_silent

section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8500
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut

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
    {S : SwitchSource E χ δ} {B : RetainedSites S} {Q : B.Pair} (P : Q.Cut)
    (K : Coef.Model p.val (p.val ^ (k+1)))
    {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p.val) R]
    (σ : R →ₐ[ZMod p.val] ZMod p.val)
    (u : I → R[ε]) (sq : ∀ i, u i ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
    (neg : ∀ i, star (u i).fst = -(u i).fst)
    (supp : SwitchInput.Supported E p (S.fieldInput B.aux) u P.support)

local notation "D" => S.fieldInput B.aux
local notation "J" => P.sites
local notation "θ" => SwitchInput.characterOn E p (D) u sq ch supp

def prefixAction : Prefix.Action point (J).stage (P.restricted K) σ where
  α := P.oldAction
  proj := P.old_projection
  β := Prefix.extend P.oldAction (θ)
  lc := Prefix.lc _ _ (Excision.restrict point (J).stage.marks (J).marks (J).stage.keep
    (P.restricted K) P.old_projection).act (SwitchInput.characterOn_lc E p (D) u sq ch supp)
  fix v := by
    by_cases h : Quiet E p v.val
    · right
      exact (Constants.restrict_silent point (J).stage.marks (J).marks (J).stage.keep
        (P.restricted K) P.old_projection v).mpr (P.diagram_silent K (old (J).stage.keep v) h)
    · left
      intro g x
      have hq := (D).fixed (old P.keep (old (J).stage.keep v)) h g
      exact Prefix.unchanged P.oldAction (θ) _
        (SwitchInput.characterOn_local E p (D) u sq ch supp v.val g hq) x
  red := Prefix.reduction _ σ _ (SwitchInput.characterOn_residue E p (D) u sq ch supp σ)
  sim := Prefix.sim P.oldAction (θ) (action_det E p _ P.prime)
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
    (P.prefixAction K σ u sq ch neg supp).β (project P.sub g) x =
      («prefix» u sq ord (ν S.changeBy g)).fst •
        (((A) g).map ((algebraMap (ZMod p.val) R).comp K.C.ρ) *ᵥ x) := by
  have he : (θ) (project P.sub g) = («prefix» u sq ord (ν S.changeBy g)).fst :=
    (SwitchInput.characterOn_apply E p (D) u sq ch supp P.sub g).trans
      (congrArg TrivSqZeroExt.fst (fieldPrefix_eq
        ((algebraMap R R[ε]).comp (algebraMap (ZMod p.val) R)) u sq ch ord S.changeBy g))
  change Prefix.extend P.oldAction (θ) (project P.sub g) x = _
  rw [Prefix.apply, he, P.old_value K g, matrix_of_frame]
  rfl

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut

#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.prefixAction
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.prefixAction_apply

end

section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8500
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut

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
    {S : SwitchSource E χ δ} {B : RetainedSites S} {Q : B.Pair} (P : Q.Cut)
    (K : Coef.Model p.val (p.val ^ (k+1)))
    {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p.val) R]
    (σ : R →ₐ[ZMod p.val] ZMod p.val)
    (u : I → R[ε]) (sq : ∀ i, u i ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
    (neg : ∀ i, star (u i).fst = -(u i).fst)
    (supp : SwitchInput.Supported E p (S.fieldInput B.aux) u P.support)

local notation "D" => S.fieldInput B.aux

local notation "A" => P.prefixAction K σ u sq ch neg supp

def directions (T : Set I) (off : ∀ i, i ∉ T → (u i).fst = 0)
    (ψ : T → Additive (GKS (supQ P.support)) →+ Fin p.val)
    (lc : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
    (pass : ∀ i : T, ∀ g : North.GQ,
      ψ i (.ofMul (π P.support g)) = (D).ψ i.val (.ofMul (π S.sites g))) :
    Prefix.Action.Directions (A) T where
  ψ := ψ
  lc := lc
  det := action_det E p (allowed_good E p P.prime P.oldGood) P.prime
  acts := by
    intro g h he
    have hα := History.head_action P.oldAction ψ he
    have hθ := SwitchInput.weight_old E p (D) u sq ch T off supp ψ pass g h
      (History.head_characters P.oldAction ψ he)
    apply LinearMap.ext
    intro x
    exact congrArg₂ (fun (a : R) (M : Module.End (ZMod p.val) (Leaf p)) =>
      a • ((LinearMap.toMatrix' M).map (algebraMap (ZMod p.val) R) *ᵥ x)) hθ hα

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut

#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.directions

end
