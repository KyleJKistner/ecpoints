import Bridge.NorthHistorySource
import Bridge.NorthHistoryReady

/-!
# Realizing the smaller support as an independent old source
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6500
namespace ECPoints.Global.NorthBridge.SwitchInput
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate

open Selmer.ProjectiveTables ScalarRealization.Compact
attribute [local instance] JetRing.finite TraceExtension.dual_finite



open ECPoints.Global.Prime Selmer.SwitchRing.Frame.Arithmetic Signed
open Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix
attribute [local instance] jet_free jet_finite

open ECPoints.Global.Prime.Excision


variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  (D : SwitchInput E p ι) [Fintype D.s] (K : Coef.Model p.val p.val)
  (odd : 2 < p.val) {m : ℕ} (hm : 0 < m)

local notation "A" => Signed.matrix E p D.hp D.good K.C K.complete D.χ
local notation "G" => Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet
local notation "Q" => fixedDiagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet m
  D.ψ D.lcψ D.fixed
local notation "δ" => Signed.multiplier E p D.hp D.good K.C K.complete

namespace Position
variable {D K odd hm} {j : ι} {e : Embeddings} (P : Position D j e)
  {b : Basis d (ZMod p) (GlobalSelmer
    (Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet))}
  {Δ : Matrix d d (Frame.B K.C m ι)} (Y : Realization D K odd hm b Δ)
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p)
  (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (neg : ∀ a, star (u a).fst = -(u a).fst)
  (supp : Supported E p D u P.S.earlier)

variable [Finite R] [FiniteDimensional (ZMod p) R]
  {l : ℕ} (nil : RingHom.ker σ.toRingHom ^ (l+1) = ⊥)

  (α : Additive North.GQ →+ Fin p.val) (hα : Signed.absolute p D.χ = α)
  (ψ : North.GQ →* R) (hψ : rawWeight E p D u sq ch = ψ)
local notation "B" => P.action σ u sq ch neg supp K
local notation "W" => smaller E p D P.i P.kept K P.M
local notation "kk" => earlier_kept E p D P.i P.kept P.M P.S P.quiet


include hα in
omit [DecidableEq ι] [Fintype D.s] [Finite R] [FiniteDimensional (ZMod p) R] in
theorem source_images (odd : 2 < p.val) (v : P.S.earlier) :
    realizesAt E p P.S.marks (AbsoluteFrame.tests E p α) (B).base v := by
  have ht : ∀ w, realizesAt E p D.M (AbsoluteFrame.tests E p α) (G) w := by
    rw [← AbsoluteFrame.local_eq E p D.χ hα]
    exact realizes E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet odd D.hquiet
  have hs := AbsoluteFrame.restrict_test E p P.M D.M P.i (AbsoluteFrame.tests E p α) (G)
    (residual_project E p D P.i P.kept K) ht
  exact AbsoluteFrame.restrict_test E p P.S.marks P.M P.S.keep (AbsoluteFrame.tests E p α) (W)
    (B).proj hs v

include hψ in
omit [DecidableEq ι] [Fintype D.s] [Finite R] [FiniteDimensional (ZMod p) R] in
theorem source_action (g : North.GQ) :
    (B).β (π P.S.earlier g) = Prefix.extend (Curve.residual E p) ψ g := by
  have ha : (B).α (π P.S.earlier g) = Curve.residual E p g := action_π E p
    (allowed_good E p (kept_p E p D (kk)) (kept_good E p D (kk))) g
  have he : characterOn E p D u sq ch supp (π P.S.earlier g) = ψ g := by
    rw [characterOn,factor_π,hψ]
  apply LinearMap.ext
  intro x
  change Prefix.extend (B).α (characterOn E p D u sq ch supp) _ x = _
  rw [Prefix.apply,Prefix.apply,ha,he]

def source : AbsoluteFrame.Source E p P.S.earlier α ψ where
  marks := P.S.marks
  hp := P.S.hp
  allowed := allowed_good E p (kept_p E p D (kk)) (kept_good E p D (kk))
  F := (B).base
  short := (Constants.restrict_short point P.S.marks P.M P.S.keep (W) (B).proj
    (project_char P.S.keep P.S.hp).symm (short P Y)).second
  images := source_images (K := K) P σ u sq ch neg supp α hα odd
  β := (B).β
  old := source_action (K := K) P σ u sq ch neg supp ψ hψ
  lc := (B).lc
  fixed := (B).fix
  data := (B).continuous_data nil (short P Y)

end Position
end ECPoints.Global.NorthBridge.SwitchInput
#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.source
