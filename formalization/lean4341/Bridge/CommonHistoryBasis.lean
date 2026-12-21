import Bridge.CommonHistoryRead

/-!
# The old columns represent the same absolute higher-order residual basis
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

variable (odd : 2 < p.val) [Finite R] {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (ψ : North.GQ →* R) (hψ : SwitchInput.rawWeight E p (S.fieldInput B.aux) u sq ch = ψ)

local notation "C" => Q.history_source K σ u sq ch neg supp odd nil ψ hψ

open CommonHistory Marked.FieldModel

variable [FiniteDimensional (ZMod p.val) R] {d : ℕ} (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (W : Source E p B.support (CommonHistory.tests E p k (decode p k χ)) ψ)
    (x : W.Lift σ (fun i => (b i).val))



local notation "y" => Q.moved K σ u sq ch neg supp odd nil ψ hψ W x


local notation "b₀" => CommonHistory.frame E p k (decode p k χ) S.baseline S.original S.prime
    S.good K S.lc S.marks S.quiet odd (fun _ h => h) b

omit [FiniteDimensional (ZMod p.val) R] in
theorem common_reps (i : Fin d) :
    ∃ z : selmerCycles (G), z.val = (A).rows (y).x i ∘ project Q.keep ∧
      classOfGlobal (G) z = (b₀) i := by
  apply (CommonHistory.represented E p k (decode p k χ) S.baseline S.original S.prime
    S.good K S.lc S.marks S.quiet odd (fun _ h => h) b i _).mpr
  have e : ((A).rows (y).x i ∘ project Q.keep) ∘ π S.sites =
      fun g => Prefix.reduce σ ((y).x.global (π B.support g) i) := by
    funext g
    have h₁ : project Q.keep (π S.sites g) = π _ g := π_projection Q.keep g
    have h₂ : project (J).stage.keep (π _ g) = π B.support g := π_projection (J).stage.keep g
    exact congrArg (fun t => Prefix.reduce σ ((y).x.global t i))
      ((congrArg (project (J).stage.keep) h₁).trans h₂)
  rw [e]
  exact (y).reps i


omit [FiniteDimensional (ZMod p.val) R] in
theorem common_basis :
    GlobalBasis (Q.restricted K) ((A).lifted (y).x) := by
  have ha (v : Nat.Primes) :
      (Frame.action (Higher.matrix E p k S.prime S.good K S.baseline) K.C.ρ).comp
        (Prime.loc point S.sites v) = localRep E p v := by
    rw [Higher.residual E p k S.prime S.good K S.baseline,action_prime]
  exact basis_quiet E p odd point ha (J).marks S.marks Q.keep (G) (Q.residual_project K)
    Q.omitted (fun v hv => by rw [Q.omitted_silent K v hv]; rfl)
    (b₀) ((A).lifted (y).x)
    (fun i => by
      erw [(A).lifted_single (y).x i]
      exact Q.common_reps K σ u sq ch neg supp odd nil ψ hψ b W x i)

end ECPoints.Conductor.HaarFinite.RetainedSites.Pair
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.common_reps
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.common_basis
