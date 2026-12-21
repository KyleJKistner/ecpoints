import Bridge.CommonHistoryModel

/-!
# From a zero old specialization to actual arithmetic columns

The argument of NorthColumnBasis is valid at switch order p^(k+1).
The only change of scalar is the projection of that order onto p.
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

private theorem nested {a g t : Set Nat.Primes} (i : a ⊆ g) (j : g ⊆ t)
    (h : GKS (supQ t)) : project i (project j h) = project (i.trans j) h := by
  obtain ⟨x,rfl⟩ := π_surjective t h
  have h₁ : project j (π t x) = π g x := π_projection j x
  have h₂ : project i (π g x) = π a x := π_projection i x
  exact (congrArg (project i) h₁).trans (h₂.trans (π_projection (i.trans j) x).symm)

omit [DecidableEq I] in
theorem base_act (g : GKS (supQ S.sites)) (x : Two → R) :
    (a₀).β (project (J).stage.keep (project P.keep g)) x =
      («prefix» u sq ord (ν S.changeBy g)).fst •
        ((((A) g).map K.C.ρ).map (algebraMap (ZMod p) R) *ᵥ x) := by
  rw [nested]
  exact P.prefixAction_apply K σ u sq ch neg supp ord g x

def Represents (x : OldContinuous.Columns (a₀).diagram (Fin d)) : Prop :=
  ∀ i, ∃ z : selmerCycles (G),
    z.val = (a₀).rows x i ∘ project P.keep ∧ classOfGlobal (G) z = (b₀) i

include Y in
theorem old_columns (zero : Δ.map (Read.oldMap (K.C.residue hm) u sq ord) = 0) :
    ∃ x : OldContinuous.Columns (a₀).diagram (Fin d),
      P.Represents K odd b σ u sq ch neg supp x := by
  have eq := P.residual_project K
  have outer := P.omitted_silent K
  have inner (v : (J).enlarged) (hv : v.val ∉ P.support) :
      (G).pos (old P.keep v) = Positive.silent _ _ :=
    Higher.quiet_residual E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
      (old P.keep v) (P.oldOmitted _ (P.keep v.property) hv)
  let lc := Prefix.Action.above_lc P.keep (G) eq (a₀)
  let fix := Prefix.Action.above_fixed P.keep (G) eq (a₀) inner outer
  have φ := Read.old_morphism (K.C.residue hm) u sq ord (F) (G) Y.source lc fix
    (P.base_act K σ u sq ch neg supp ord)
  obtain ⟨z,hz⟩ := Specialize.representatives φ (Prefix.reduce σ)
    (Read.old_residue (K.C.residue hm) u sq ord σ) Y.realizes zero
  let x := Prefix.Action.previous P.keep (G) eq (a₀) inner outer z
  refine ⟨x,?_⟩
  intro i
  obtain ⟨w,hw,hw'⟩ := hz i
  refine ⟨w,?_,hw'⟩
  rw [hw]
  exact funext fun g => congrArg (Prefix.reduce σ)
    (Prefix.Action.previous_global P.keep (G) eq (a₀) inner outer z g i).symm

end RetainedSites.Pair.Cut
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.base_act
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.old_columns
