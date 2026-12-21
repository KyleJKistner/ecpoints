import Bridge.NorthHistoryAssembly
import Bridge.NorthHistoryClasses

/-!
# A residual basis chosen before choosing the enlarged support
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve Selmer Primitive Bar Boundary ContinuousFibre ResidualRows
open ECPoints.Local.Points FibreSubgroup AllPlaces
open scoped Classical ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

namespace SwitchInput
open Signed Selmer.SwitchRing.Frame.Arithmetic KummerPreimage
variable {ι : Type} (D : SwitchInput E p ι) (odd : 2 < p.val)
  (K : Coef.Model p.val p.val)
  (α : Additive North.GQ →+ Fin p.val) (hα : Signed.absolute p D.χ = α)
  {d : ℕ} (b : Module.Basis (Fin d) (ZMod p) (tupleSel E p α))

local notation "G" => Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet

def absoluteEquiv : GlobalSelmer (G) ≃ₗ[ZMod p] tupleSel E p α :=
  (selmerEquiv E p D odd K).trans (LinearEquiv.ofEq _ _ (congrArg (tupleSel E p) hα))

def transported : Module.Basis (Fin d) (ZMod p) (GlobalSelmer (G)) :=
  b.map (absoluteEquiv E p D odd K α hα).symm

theorem transported_spec (i : Fin d) :
    absoluteEquiv E p D odd K α hα (transported E p D odd K α hα b i) = b i := by
  rw [transported,Module.Basis.map_apply,LinearEquiv.apply_symm_apply]


private theorem frame_iff {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W] {X Y Z : Submodule (ZMod p) W}
    (e : V ≃ₗ[ZMod p] X)
    (h : X = Y) (j : Y = Z) (a : Module.Basis (Fin d) (ZMod p) Z)
    (F : V → Prop) (A : W → Prop) (cond : ∀ b, F b ↔ A (e b).val) (i : Fin d) :
    F (a.map ((e.trans (LinearEquiv.ofEq X Y h)).trans (LinearEquiv.ofEq Y Z j)).symm i) ↔
      A (a i).val := by
  subst Z
  subst Y
  rw [Module.Basis.map_apply,cond]
  change A (e (e.symm (a i))).val ↔ _
  rw [LinearEquiv.apply_symm_apply]

theorem represented (i : Fin d) (y : GKS (supQ D.s) → Leaf p) :
    (∃ z : selmerCycles (G), z.val = y ∧
      classOfGlobal (G) z = transported E p D odd K α hα b i) ↔
      AbsoluteFrame.Represents E p (y ∘ π D.s) (b i).val := by
  exact frame_iff p (conditionsEquiv E p (allowed_good E p D.hp D.good)
    D.M (localTest E p D.χ) (G)
    (signed_eq E p D.hp D.good K.C (TateData.coefficient (tateData E p D.hp D.good)
      K.C K.complete) D.χ)
    (realizes E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet odd D.hquiet)
    (outside_test E p D.hp D.good D.χ D.lc)) (tupleSel_eq E p D.χ).symm
    (congrArg (tupleSel E p) hα) b
    (fun w => ∃ z : selmerCycles (G), z.val = y ∧ classOfGlobal (G) z = w)
    (AbsoluteFrame.Represents E p (y ∘ π D.s))
    (fun w => AbsoluteFrame.conditions_iff E p (allowed_good E p D.hp D.good)
    D.M (localTest E p D.χ) (G)
    (signed_eq E p D.hp D.good K.C (TateData.coefficient (tateData E p D.hp D.good)
      K.C K.complete) D.χ)
    (realizes E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet odd D.hquiet)
    (outside_test E p D.hp D.good D.χ D.lc) w y) i

end SwitchInput
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.SwitchInput.transported_spec
#print axioms ECPoints.Global.NorthBridge.SwitchInput.represented
