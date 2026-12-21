import Bridge.CommonHistorySlope
import Bridge.CommonHistoryBasis

/-!
# Pair reading, basis and shared field after excising the auxiliary labels

These are the analogues of CommonHistoryPair, CommonHistoryRead and
CommonHistoryBasis for a cut support. The two ambient labels do not
enter any of the earlier source terms.
-/
noncomputable section
section
set_option autoImplicit false
set_option maxHeartbeats 2900000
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
    {S : SwitchSource E χ δ} {B : RetainedSites S} {Q : B.Pair} (P : Q.Cut)
    (K : Coef.Model p.val (p.val ^ (k+1)))
    {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p.val) R]
    (σ : R →ₐ[ZMod p.val] ZMod p.val)
    (u : I → R[ε]) (sq : ∀ i, u i ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
    (neg : ∀ i, star (u i).fst = -(u i).fst)
    (supp : SwitchInput.Supported E p (S.fieldInput B.aux) u P.support)

local notation "D" => S.fieldInput B.aux

local notation "A" => P.prefixAction K σ u sq ch neg supp


local notation "J" => P.sites
local notation "G" => Higher.diagram E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
local notation "α" => CommonHistory.tests E p k (decode p k χ)

theorem history_short :
    Constants.Short (P.restricted K) (form (ZMod p)) (character ((J).keep (J).hp)) := by
  have hs := Higher.chart_short E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
    S.changeBy S.cont S.fixed Nat.one_pos (fun _ h => h)
  exact Constants.restrict_short point (J).marks S.marks P.keep (G) (P.residual_project K)
    (project_char P.keep ((J).keep (J).hp)).symm hs

theorem history_images (odd : 2 < p.val) (v : P.support) :
    realizesAt E p P.marks (α) (A).base v := by
  have h := CommonHistory.test E p k (decode p k χ) S.baseline S.original S.prime
    S.good K S.lc S.marks S.quiet odd (fun _ h => h)
  have j := AbsoluteFrame.restrict_test E p (J).marks S.marks P.keep (α) (G)
    (P.residual_project K) h
  exact AbsoluteFrame.restrict_test E p P.marks (J).marks (J).stage.keep (α)
    (P.restricted K) P.old_projection j v

theorem history_action (g : North.GQ) :
    (A).β (π P.support g) =
      Prefix.extend (Curve.residual E p) (SwitchInput.rawWeight E p (D) u sq ch) g := by
  have ha : P.oldAction (π P.support g) = Curve.residual E p g :=
    action_π E p (allowed_good E p P.prime P.oldGood) g
  have he : SwitchInput.characterOn E p (D) u sq ch supp (π P.support g) =
      SwitchInput.rawWeight E p (D) u sq ch g := by
    rw [SwitchInput.characterOn,factor_π]
  apply LinearMap.ext
  intro x
  change Prefix.extend P.oldAction (SwitchInput.characterOn E p (D) u sq ch supp) _ x = _
  rw [Prefix.apply,Prefix.apply,ha,he]


variable (odd : 2 < p.val) [Finite R] {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (ψ : North.GQ →* R) (hψ : SwitchInput.rawWeight E p (S.fieldInput B.aux) u sq ch = ψ)

def history_source : CommonHistory.Source E p P.support (α) ψ where
  marks := P.marks
  hp := P.prime
  allowed := allowed_good E p P.prime P.oldGood
  F := (A).base
  short := (Constants.restrict_short point P.marks (J).marks (J).stage.keep (P.restricted K)
    P.old_projection (project_char (J).stage.keep P.prime).symm (P.history_short K)).second
  images := P.history_images K σ u sq ch neg supp odd
  β := (A).β
  old g := (P.history_action K σ u sq ch neg supp g).trans
    (congrArg (fun w => Prefix.extend (Curve.residual E p) w g) hψ)
  lc := (A).lc
  fixed := (A).fix
  data := (A).continuous_data nil (P.history_short K)

local notation "C" => P.history_source K σ u sq ch neg supp odd nil ψ hψ

def history_directions {T : Type} (L : Prefix.Action.Directions (A) T) :
    (C).Directions T where
  δ := L.ψ
  lc := L.lc
  acts := L.acts

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.history_source
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.history_directions

end
section
set_option autoImplicit false
set_option maxHeartbeats 2900000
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
    {S : SwitchSource E χ δ} {B : RetainedSites S} {Q : B.Pair} (P : Q.Cut)
    (K : Coef.Model p.val (p.val ^ (k+1)))
    {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p.val) R]
    (σ : R →ₐ[ZMod p.val] ZMod p.val)
    (u : I → R[ε]) (sq : ∀ i, u i ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
    (neg : ∀ i, star (u i).fst = -(u i).fst)
    (supp : SwitchInput.Supported E p (S.fieldInput B.aux) u P.support)

local notation "D" => S.fieldInput B.aux

local notation "A" => P.prefixAction K σ u sq ch neg supp


local notation "J" => P.sites
local notation "G" => Higher.diagram E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
local notation "α" => CommonHistory.tests E p k (decode p k χ)

variable (odd : 2 < p.val) [Finite R] {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (ψ : North.GQ →* R) (hψ : SwitchInput.rawWeight E p (S.fieldInput B.aux) u sq ch = ψ)

local notation "C" => P.history_source K σ u sq ch neg supp odd nil ψ hψ

open CommonHistory Marked.FieldModel

variable [FiniteDimensional (ZMod p.val) R] {d : ℕ} {b : Fin d → residualH1 E p}
    (W : Source E p P.support (CommonHistory.tests E p k (decode p k χ)) ψ)
    (x : W.Lift σ b)

abbrev moved := Source.Lift.move (C) x

local notation "y" => P.moved K σ u sq ch neg supp odd nil ψ hψ W x

theorem common_table :
    (A).history odd nil (P.history_short K) (y).x (J).old = W.table odd (J).old x.x :=
  Source.Lift.move_table (C) odd (J).old x

include Q K sq ch neg supp nil hψ in
theorem common_ready :
    (W.table odd (J).old x.x).Symmetric ∧
      ∀ v, selected (J).marks (J).stage.prior v →
        (W.table odd (J).old x.x).Silent (History.frobenius P.support v.val) := by
  let _ := P.finite.fintype
  rw [← P.common_table K σ u sq ch neg supp odd nil ψ hψ W x]
  exact (A).history_ready odd nil (P.history_short K) (y).x E (action_prime E p _)
    ((J).quiet P.quiet) (J).old (J).old_set

variable (e : Embeddings)

theorem common_target :
    letI := P.finite.fintype
    (A).weighted_target odd nil (P.history_short K) (y).x e =
      History.difference p (W.table odd (J).old x.x)
        Q.left Q.right (weights p e (J).marks.q₀) (weights p e (J).marks.q₁) := by
  let _ := P.finite.fintype
  rw [(J).history_target (A) odd nil (P.history_short K) (y).x e P.quiet,
    P.common_table K σ u sq ch neg supp odd nil ψ hψ W x]
  rfl

variable {F : Type} [Group F]
  (m : Recording (W.table odd (sitesWithin P.previous P.contains) x.x) F)

theorem common_classes
    {g₀ g₁ : m.Q} (hg₀ : m.descend.Silent g₀) (hg₁ : m.descend.Silent g₁)
    (left : History.Matches m Q.left (weights p e (J).marks.q₀) g₀)
    (right : History.Matches m Q.right (weights p e (J).marks.q₁) g₁) :
    letI := P.finite.fintype
    (A).weighted_target odd nil (P.history_short K) (y).x e =
      (m.descend.value g₁ - m.descend.value g₀)ᵀ := by
  let _ := P.finite.fintype
  exact (P.common_target K σ u sq ch neg supp odd nil ψ hψ W x e).trans
    (History.difference_of_matches m hg₀ hg₁ left right)

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.common_ready
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.common_target
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.common_classes

end
section
set_option autoImplicit false
set_option maxHeartbeats 2900000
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
    {S : SwitchSource E χ δ} {B : RetainedSites S} {Q : B.Pair} (P : Q.Cut)
    (K : Coef.Model p.val (p.val ^ (k+1)))
    {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p.val) R]
    (σ : R →ₐ[ZMod p.val] ZMod p.val)
    (u : I → R[ε]) (sq : ∀ i, u i ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
    (neg : ∀ i, star (u i).fst = -(u i).fst)
    (supp : SwitchInput.Supported E p (S.fieldInput B.aux) u P.support)

local notation "D" => S.fieldInput B.aux

local notation "A" => P.prefixAction K σ u sq ch neg supp


local notation "J" => P.sites
local notation "G" => Higher.diagram E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
local notation "α" => CommonHistory.tests E p k (decode p k χ)

variable (odd : 2 < p.val) [Finite R] {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (ψ : North.GQ →* R) (hψ : SwitchInput.rawWeight E p (S.fieldInput B.aux) u sq ch = ψ)

local notation "C" => P.history_source K σ u sq ch neg supp odd nil ψ hψ

open CommonHistory Marked.FieldModel

variable [FiniteDimensional (ZMod p.val) R] {d : ℕ} (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (W : Source E p P.support (CommonHistory.tests E p k (decode p k χ)) ψ)
    (x : W.Lift σ (fun i => (b i).val))



local notation "y" => P.moved K σ u sq ch neg supp odd nil ψ hψ W x


local notation "b₀" => CommonHistory.frame E p k (decode p k χ) S.baseline S.original S.prime
    S.good K S.lc S.marks S.quiet odd (fun _ h => h) b

omit [FiniteDimensional (ZMod p.val) R] in
theorem common_reps (i : Fin d) :
    ∃ z : selmerCycles (G), z.val = (A).rows (y).x i ∘ project P.keep ∧
      classOfGlobal (G) z = (b₀) i := by
  apply (CommonHistory.represented E p k (decode p k χ) S.baseline S.original S.prime
    S.good K S.lc S.marks S.quiet odd (fun _ h => h) b i _).mpr
  have e : ((A).rows (y).x i ∘ project P.keep) ∘ π S.sites =
      fun g => Prefix.reduce σ ((y).x.global (π P.support g) i) := by
    funext g
    have h₁ : project P.keep (π S.sites g) = π _ g := π_projection P.keep g
    have h₂ : project (J).stage.keep (π _ g) = π P.support g := π_projection (J).stage.keep g
    exact congrArg (fun t => Prefix.reduce σ ((y).x.global t i))
      ((congrArg (project (J).stage.keep) h₁).trans h₂)
  rw [e]
  exact (y).reps i


omit [FiniteDimensional (ZMod p.val) R] in
theorem common_basis :
    GlobalBasis (P.restricted K) ((A).lifted (y).x) := by
  have ha (v : Nat.Primes) :
      (Frame.action (Higher.matrix E p k S.prime S.good K S.baseline) K.C.ρ).comp
        (Prime.loc point S.sites v) = localRep E p v := by
    rw [Higher.residual E p k S.prime S.good K S.baseline,action_prime]
  exact basis_quiet E p odd point ha (J).marks S.marks P.keep (G) (P.residual_project K)
    P.omitted (fun v hv => by rw [P.omitted_silent K v hv]; rfl)
    (b₀) ((A).lifted (y).x)
    (fun i => by
      erw [(A).lifted_single (y).x i]
      exact P.common_reps K σ u sq ch neg supp odd nil ψ hψ b W x i)

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.common_reps
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.common_basis

end
