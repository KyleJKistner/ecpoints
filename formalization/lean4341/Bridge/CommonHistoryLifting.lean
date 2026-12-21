import Bridge.CommonHistoryColumns

/-!
# Extract the prior lift using only a zero old specialization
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

open CommonHistory

omit [DecidableEq I] in
theorem represents_iff (x : OldContinuous.Columns (a₀).diagram (Fin d)) :
    P.Represents K odd b σ u sq ch neg supp x ↔
      ∀ i, AbsoluteFrame.Represents E p
        (fun g => Prefix.reduce σ (x.global (π P.support g) i)) (b i).val := by
  unfold Represents
  apply forall_congr'
  intro i
  rw [CommonHistory.represented E p k (decode p k χ) S.baseline S.original S.prime
    S.good K S.lc S.marks S.quiet odd (fun _ h => h) b i _]
  have e : ((a₀).rows x i ∘ project P.keep) ∘ π S.sites =
      fun g => Prefix.reduce σ (x.global (π P.support g) i) := by
    funext g
    have h₁ : project P.keep (π S.sites g) = π _ g := π_projection P.keep g
    have h₂ : project (J).stage.keep (π _ g) = π P.support g := π_projection (J).stage.keep g
    exact congrArg (fun t => Prefix.reduce σ (x.global t i))
      ((congrArg (project (J).stage.keep) h₁).trans h₂)
  rw [e]

variable [Finite R] {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (ψ : North.GQ →* R) (hψ : SwitchInput.rawWeight E p (S.fieldInput B.aux) u sq ch = ψ)

local notation "W" => P.history_source K σ u sq ch neg supp odd nil ψ hψ

include Y in
theorem lift_of_zero (zero : Δ.map (Read.oldMap (K.C.residue hm) u sq ord) = 0) :
    Nonempty ((W).Lift σ (fun i => (b i).val)) := by
  obtain ⟨x, hx⟩ := P.old_columns K odd hm b Y σ u sq ch neg supp ord zero
  exact ⟨x, (P.represents_iff K odd b σ u sq ch neg supp x).mp hx⟩

end RetainedSites.Pair.Cut
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.represents_iff
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.lift_of_zero
