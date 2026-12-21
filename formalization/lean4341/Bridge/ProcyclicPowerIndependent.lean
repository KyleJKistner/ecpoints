import Bridge.ProcyclicPowerCompareAction
import Bridge.ProcyclicPowerDeckResidues
import Bridge.ProcyclicPowerDual

/-!
# Sufficient geometric compatibility for model independence

A morphism of group schemes realizes the comparison on geometric
points. The supplied inverse rotation acts on these points by reading
coordinate i−1. The only module condition is its contragredient action
at the distinguished cyclotomic root.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 220000

namespace ECPoints.Global.RelativeVariety
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve CategoryTheory
open Selmer Selmer.Primitive Selmer.Bar Selmer.FibreSubgroup KummerPreimage
open ECPoints.Global.CyclotomicVariety
open scoped MonObj Fin.CommRing Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  {α : Additive GQ →+ Fin (p.val ^ (k+1))}
local notation "Qb" => AlgebraicClosure ℚ
local notation "Z₀" => ZMod (p.val ^ (k+1))
local notation "T" => SAV.Selmer.QpZp p.val

structure Comparison (D : Model E p k α) (X : SAV.AbVar ℚ)
    (H : AddSubgroup ((Z₀) → (variety E).Point Qb))
    (e : X.Point Qb ≃+ H) where
  trace : ∀ x, x ∈ H ↔ Residues.traceCondition p k E x
  map : X.sch ⟶ D.variety.sch
  [group : IsMonHom map]
  agrees : ∀ x, Residues.geom D H trace (Push.point X D.variety map Qb x) = e x
  back : X.sch ⟶ X.sch
  [rotation : IsMonHom back]
  inverse : ∀ x i, (e (Push.point X X back Qb x)).val i = (e x).val (i-1)

attribute [instance] Comparison.group Comparison.rotation


namespace Comparison
variable {D : Model E p k α} {X : SAV.AbVar ℚ}
  {H : AddSubgroup (ZMod (p.val ^ (k+1)) → (variety E).Point (AlgebraicClosure ℚ))}
  {e : X.Point (AlgebraicClosure ℚ) ≃+ H} (c : Comparison D X H e)
local notation "A₀" => D.variety
local notation "S₀" => X.SelInf ℚ p.val
local notation "S₁" => SAV.AbVar.SelInf (A₀) ℚ p.val

theorem bijective : Function.Bijective (Push.point X D.variety c.map Qb) := by
  have h : ⇑(Push.point X D.variety c.map Qb) =
      ⇑(e.trans (Residues.geom D H c.trace).symm) := by
    funext x
    apply (Residues.geom D H c.trace).injective
    rw [c.agrees,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rw [h]
  exact AddEquiv.bijective _

theorem point_comm (x : X.Point Qb) :
    Push.point X D.variety c.map Qb (Push.point X X c.back Qb x) =
      Push.point D.variety D.variety D.deck.inv Qb (Push.point X D.variety c.map Qb x) := by
  apply (Residues.geom D H c.trace).injective
  refine Subtype.ext (funext fun i => ?_)
  change _ = (Residues.geom D H c.trace
    ((Residues.turn D).symm (Push.point X D.variety c.map Qb x))).val i
  rw [c.agrees,Residues.geom_inverse,c.agrees,c.inverse]

theorem comm : c.back ≫ c.map = c.map ≫ D.deck.inv :=
  Push.comm_of_point X D.variety c.map c.back D.deck.inv c.point_comm


def selmerEquiv : (S₀) ≃+ (S₁) :=
  Push.selEquiv X D.variety c.map c.bijective ℚ p.val

theorem selmer_symm (y : S₁) :
    c.selmerEquiv.symm (D.rotation.symm y) =
      Push.limit X X c.back ℚ p.val (c.selmerEquiv.symm y) :=
  Push.selEquiv_symm_comm X D.variety c.map c.back D.deck.inv c.point_comm
    ℚ p.val c.bijective y

def dual : ((S₀) →+ T) ≃+ ((S₁) →+ T) :=
  Push.dualEquiv X D.variety c.map ℚ p.val c.bijective (T)

theorem dual_apply (v : (S₀) →+ T) (y : S₁) :
    c.dual v y = v (c.selmerEquiv.symm y) := rfl


variable (K : Coef.Model p.val (p.val ^ (k+1))) (odd : 3 ≤ p.val)

def Compatible (L : Module K.A ((S₀) →+ T)) : Prop :=
  letI := L
  ∀ (v : (S₀) →+ T) (x : S₀), (K.C.u • v) x = v (Push.limit X X c.back ℚ p.val x)

def dualLinear (odd : 3 ≤ p.val) (L : Module K.A ((S₀) →+ T)) (hc : c.Compatible K L) :
    letI := L
    letI := D.dualModule K odd
    ((S₀) →+ T) ≃ₗ[K.A] ((S₁) →+ T) := by
  letI := L
  letI := D.dualModule K odd
  have hr : ∀ v, c.dual.toAddMonoidHom (K.C.u • v) = K.C.u • c.dual.toAddMonoidHom v := by
    intro v
    apply DFunLike.ext
    intro y
    change c.dual (K.C.u • v) y = (K.C.u • c.dual v) y
    rw [c.dual_apply,hc v,D.dual_root K odd,c.dual_apply,c.selmer_symm]
  exact { c.dual with
    map_smul' := Adic.linear_into K.C (K.C.digits ZMod.intCast_surjective)
      (D.dual_separated K odd) c.dual.toAddMonoidHom hr }

theorem dualLinear_apply (L : Module K.A ((S₀) →+ T)) (hc : c.Compatible K L)
    (v : (S₀) →+ T) (y : S₁) :
    c.dualLinear K odd L hc v y = v (c.selmerEquiv.symm y) := rfl

end Comparison

end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.Comparison.comm
#print axioms ECPoints.Global.RelativeVariety.Comparison.selmerEquiv
#print axioms ECPoints.Global.RelativeVariety.Comparison.selmer_symm
#print axioms ECPoints.Global.RelativeVariety.Comparison.dualLinear
#print axioms ECPoints.Global.RelativeVariety.Comparison.dualLinear_apply
