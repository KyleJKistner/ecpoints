import Bridge.NorthHistoryBasis

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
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
  {ι : Type} {d : ℕ} [Fintype ι] [DecidableEq ι]
  (D : SwitchInput E p ι) [Fintype D.s] (K : Coef.Model p.val p.val)
  (odd : 2 < p.val) {m : ℕ} (hm : 0 < m)

namespace Position
variable {D K odd hm} {j : ι} {e : Embeddings} (P : Position D j e)
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p)
  (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (neg : ∀ a, star (u a).fst = -(u a).fst)
  (supp : Supported E p D u P.S.earlier)

  (x : OldContinuous.Columns (P.action σ u sq ch neg supp K).diagram (Fin d))
  (α : Additive North.GQ →+ Fin p.val) (hα : Signed.absolute p D.χ = α)
  (b : Module.Basis (Fin d) (ZMod p) (tupleSel E p α))

local notation "B" => P.action σ u sq ch neg supp K

omit [DecidableEq ι] [Fintype D.s] in
theorem absolute_rows (i : Fin d) (g : North.GQ) :
    (B).rows x i (project P.i (π D.s g)) =
      Prefix.reduce σ (x.global (π P.S.earlier g) i) := by
  have h₁ : project P.i (π D.s g) = π _ g := π_projection P.i g
  have h₂ : project P.S.keep (π _ g) = π P.S.earlier g := π_projection P.S.keep g
  exact congrArg (fun t => Prefix.reduce σ (x.global t i)) ((congrArg (project P.S.keep) h₁).trans h₂)

omit [DecidableEq ι] [Fintype D.s] in
theorem given_iff :
    Given P (b := transported E p D odd K α hα b) σ u sq ch neg supp x ↔
      ∀ i : Fin d, AbsoluteFrame.Represents E p
        (fun g : North.GQ => Prefix.reduce σ (x.global (π P.S.earlier g) i)) (b i).val := by
  apply forall_congr'
  intro i
  have e : ((B).rows x i ∘ project P.i) ∘ π D.s =
      fun g : North.GQ => Prefix.reduce σ (x.global (π P.S.earlier g) i) :=
    funext (absolute_rows P σ u sq ch neg supp x i)
  rw [← e]
  exact represented E p D odd K α hα b i _

end Position
end ECPoints.Global.NorthBridge.SwitchInput
#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.given_iff
