import Bridge.CommonHistoryLifting

/-!
# Comparison of the finite matrix with the actual weighted target

The group-ring variables have order p^(k+1). Their images in the
dual numbers have order dividing p. Prefix and direction comparisons
are the two distinct uses of this passage to order p.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 9000
set_option maxErrors 6

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.Global.RelativeVariety Residues
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.ContinuousFibre Selmer.ResidualRows
open Selmer.Frobenius Selmer.ProjectiveTables
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Selmer.Normalize Matrix DualNumber TrivSqZeroExt
open Function Module Filter Topology
open ECPoints.Global.Prime.Excision
open scoped Classical Fin.CommRing ECPoints.Tate Selmer.Pairing

variable {p : Nat.Primes} {k d m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}

open ECPoints.Global.Prime
open ECPoints.Global.Prime.Excision.Marked.FieldModel
open ECPoints.PrimePowerSwitch

namespace RetainedSites.Pair.Cut

attribute [local instance] SwitchSource.finite
variable {S : SwitchSource E χ δ} {B : RetainedSites S} {Q : B.Pair} (P : Q.Cut)
  (K : Coef.Model p.val (p.val ^ (k+1)))
  (odd : 2 < p.val) (hm : 0 < m)
  (b : Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
  {Δ : Matrix (Fin d) (Fin d) (Frame.B K.C m I)}
  (Y : S.Framed K odd hm b Δ)
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p)
  (u : I → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (neg : ∀ i, star (u i).fst = -(u i).fst)
  (supp : SwitchInput.Supported E p (S.fieldInput B.aux) u P.support)
  (ord : ((p.val ^ (k+1) : ℕ) : R[ε]) = 0)

local notation "G" => Higher.diagram E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
local notation "A" => Higher.matrix E p k S.prime S.good K S.baseline
local notation "D" => Higher.multiplier E p k S.prime S.good K
local notation "F" => Higher.fixedDiagram E p k S.prime S.good K S.baseline S.lc S.marks
  S.quiet m S.changeBy S.cont S.fixed
local notation "b₀" => CommonHistory.frame E p k (decode p k χ) S.baseline S.original S.prime
  S.good K S.lc S.marks S.quiet odd (fun _ h => h) b

local notation "a₀" => P.prefixAction K σ u sq ch neg supp
local notation "J" => P.sites

variable [Finite R] [FiniteDimensional (ZMod p) R] {l : ℕ}
  (nil : RingHom.ker σ.toRingHom ^ (l+1) = ⊥)
  (i : I) (eps : u i = ε) (other : ∀ j, j ≠ i → (u j).snd = 0)
  (e : Q.Marking i)

local notation "h₀" => RetainedSites.Pair.Cut.history_short P K

variable (x : OldContinuous.Columns (P.prefixAction K σ u sq ch neg supp).diagram (Fin d))

local notation "t₀" => Prefix.Action.table (a₀) odd nil (h₀) x
local notation "r₀" => Prefix.Action.record (a₀) odd nil (h₀) x
local notation "j₀" => Prefix.Action.reduction (a₀) odd nil (h₀) x
local notation "d₀" => Prefix.Action.weighted_dir (a₀) odd nil (h₀) x e.embedding
local notation "z₀" => Prefix.Action.weighted_target (a₀) odd nil (h₀) x e.embedding

include Y eps other in
theorem jet_comparison
    (basis : GlobalBasis (P.restricted K) ((a₀).lifted x))
    (reps : P.Represents K odd b σ u sq ch neg supp x) :
    letI := P.finite.fintype
    Transfer.Joined (JetRing.m σ.toRingHom)
      (Δ.map (Read.scalarMap (K.C.residue hm) u sq ord)) (Pairing.deform 0 (z₀)) := by
  let _ := P.finite.fintype
  have eq := (r₀).realize.line ((J).keep (J).hp)
  have scale (g : GKS (supQ (J).enlarged)) : (t₀).descend.χ ((t₀).π g) =
      algebraMap (ZMod p) R (((r₀).roots.χ (r₀).model.action).comp (t₀).π g) := by
    rw [eq]
    exact (a₀).scale odd nil (h₀) x g
  have dims := Constants.restrict_dims point (J).marks S.marks P.keep (G)
    (P.residual_project K) Y.input.dims
  have slope := P.direction e.embedding i (a₀) odd nil (h₀) x e.slope
  have rep (g : GKS (supQ S.sites)) (z : Two → R) :
      (t₀).descend.L ((t₀).π (project P.keep g)) z = («prefix» u sq ord (ν S.changeBy g)).fst •
      ((((A) g).map K.C.ρ).map (algebraMap (ZMod p) R) *ᵥ z) := by
    rw [(a₀).apply]
    exact P.base_act K σ u sq ch neg supp ord g z
  have quiet (v : S.sites) (hv : v.val ∉ (J).enlarged) :
      (F).base.pos v = Positive.silent _ _ :=
    Higher.quiet_base E p k S.prime S.good K S.baseline S.lc S.marks S.quiet m S.changeBy
      S.cont S.fixed v (P.omitted _ v.property hv)
  refine Read.Arbitrary.signed_joined E p P.keep (J).marks S.marks ((J).keep (J).hp)
    odd P.omitted (K.C.residue hm) u sq ord (P.residual_project K) (r₀).lc (d₀)
    (F) S.marks.q₀ Y.n Y.input Y.realizes (j₀) (fun _ _ => rfl) scale (S.at_prime K)
    quiet (P.omitted_silent K)
    (Higher.residual_short E p k S.prime S.good K S.baseline S.lc S.marks S.quiet)
    (S.either_silent K) i eps other (fun g => S.changeBy i (.ofMul g)) (fun _ => rfl)
    slope rep eq (x := (a₀).columns x) ?_ reps nil
  exact (a₀).weighted_endpoint odd nil (h₀) x e.embedding E (fun _ => action_prime E p _ _)
    ((J).quiet P.quiet) (P.matched e.embedding i e.slope) dims basis

end RetainedSites.Pair.Cut
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.jet_comparison
