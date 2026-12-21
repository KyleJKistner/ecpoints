import Bridge.PrimeColumnPrefix
import Bridge.PrimeColumnMorphism
import Bridge.PrimeColumnBasis
import Bridge.NorthPrefixTest

/-!
# Automatic old columns on the small support

When the old specialization of the simultaneous matrix is zero, the
corresponding fibre cycles and their residual coordinates are supplied
by the same realization, including descent past the two new marks.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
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


local notation "B" => action P σ u sq ch neg supp K

include Y in
theorem old_columns (zero : Δ.map (Read.oldMap (K.C.residue hm) u sq ch) = 0) :
    ∃ x : OldContinuous.Columns (B).diagram d, Given P (b := b) σ u sq ch neg supp x := by
  let := P.fs
  have eq := residual_project E p D P.i P.kept K
  have outer := silent_omitted E p D P.kept K
  have inner (v : P.s) (hv : v.val ∉ P.S.earlier) :
      (G).pos (old P.i v) = Positive.silent _ _ :=
    silent_omitted E p D (earlier_kept E p D P.i P.kept P.M P.S P.quiet) K _ hv
  let Q₀ := fixedDiagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet m
    D.ψ D.lcψ D.fixed
  let lc := Prefix.Action.above_lc P.i (G) eq (B)
  let fixed := Prefix.Action.above_fixed P.i (G) eq (B) inner outer
  have φ := Read.old_morphism (K.C.residue hm) u sq ch Q₀ (G)
    Y.source lc fixed
    (prefixAction_apply E p D P.i P.kept K P.M P.S P.quiet σ u sq ch neg supp)
  obtain ⟨z,hz⟩ := Specialize.representatives φ (Prefix.reduce σ)
    (Read.old_residue (K.C.residue hm) u sq ch σ) Y.realizes zero
  let x := Prefix.Action.previous P.i (G) eq (B) inner outer z
  refine ⟨x,?_⟩
  intro a
  obtain ⟨w,hw,hw'⟩ := hz a
  refine ⟨w,?_,hw'⟩
  rw [hw]
  exact funext fun g => congrArg (Prefix.reduce σ)
    (Prefix.Action.previous_global P.i (G) eq (B) inner outer z g a).symm

end Position
end ECPoints.Global.NorthBridge.SwitchInput
#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.old_columns
