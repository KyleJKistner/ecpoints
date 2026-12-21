import Bridge.CommonHistoryBase
import Bridge.PowerConstant

/-!
# Higher-order intrinsic tests and absolute labels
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


open ECPoints.Global.Prime ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame Frobenius

namespace CommonHistory

open scoped Fin.CommRing
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  {s : Set Nat.Primes}
  (a : Additive North.GQ →+ Fin (p.val ^ (k+1)))
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val ^ (k+1)))
  (ha : Higher.absolute p k χ = a)

def tests (q : Nat.Primes) : Submodule (ZMod p) (classesAt E p q) :=
  Higher.space E p k q (a.comp (MonoidHom.toAdditive (North.loc q)))

include ha in
theorem local_eq :
    Higher.localTest E p k χ = tests E p k a := by
  subst a
  funext q
  unfold Higher.localTest tests
  congr 1
  apply AddMonoidHom.ext
  intro j
  exact congrArg (fun g => χ (.ofMul g)) (loc_square s q j.toMul).symm

variable (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
    (K : Coef.Model p.val (p.val ^ (k+1)))
    (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))
    (M : Prime.Marks s) (quiet : Set s)
    (odd : 2 < p.val) (hq : ∀ v ∈ quiet, Quiet E p v.val)
    {d : ℕ} (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k a))

local notation "G" => Higher.diagram E p k hp good K χ lc M quiet

include ha hq odd in
theorem test (v : s) :
    realizesAt E p M (tests E p k a) (G) v := by
  rw [← local_eq E p k a χ ha]
  exact Higher.realizes E p k hp good K χ lc M quiet odd hq v

def absolute : GlobalSelmer (G) ≃ₗ[ZMod p] Higher.tupleSel E p k a :=
  (Higher.residualEquiv E p k hp good K χ lc M quiet odd hq).trans
    (LinearEquiv.ofEq _ _ (congrArg (Higher.tupleSel E p k) ha))

def frame : Module.Basis (Fin d) (ZMod p) (GlobalSelmer (G)) :=
  b.map (absolute E p k a χ ha hp good K lc M quiet odd hq).symm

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


theorem represented (i : Fin d) (y : GKS (supQ s) → Leaf p) :
    (∃ z : selmerCycles (G), z.val = y ∧
      classOfGlobal (G) z = frame E p k a χ ha hp good K lc M quiet odd hq b i) ↔
      AbsoluteFrame.Represents E p (y ∘ π s) (b i).val := by
  exact frame_iff p
    (conditionsEquiv E p (allowed_good E p hp good) M (Higher.localTest E p k χ) (G)
      (Higher.residual E p k hp good K χ)
      (Higher.realizes E p k hp good K χ lc M quiet odd hq)
      (Higher.outside_test E p k hp good K χ lc))
    (Higher.tupleSel_eq E p k χ).symm (congrArg (Higher.tupleSel E p k) ha) b
    (fun w => ∃ z : selmerCycles (G), z.val = y ∧ classOfGlobal (G) z = w)
    (AbsoluteFrame.Represents E p (y ∘ π s))
    (fun w => AbsoluteFrame.conditions_iff E p (allowed_good E p hp good)
      M (Higher.localTest E p k χ) (G)
      (Higher.residual E p k hp good K χ)
      (Higher.realizes E p k hp good K χ lc M quiet odd hq)
      (Higher.outside_test E p k hp good K χ lc) w y) i

end CommonHistory
end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.CommonHistory.test
#print axioms ECPoints.Global.NorthBridge.CommonHistory.represented
