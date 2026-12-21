import Bridge.ProcyclicPowerSigns
import Bridge.IntegralAction
import Bridge.CharacterGeneration
import Bridge.RelativeScalars

/-!
# The action on the geometric dual at all prime-power orders

Transfer the completed action from the relative tuple model and
characterize it by the inverse of the geometric rotation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 230000

namespace ECPoints.Global.RelativeVariety.Model
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.RelativeTwist
open ECPoints.PadicChart
open Selmer Selmer.Primitive Selmer.Bar Selmer.FibreSubgroup KummerPreimage
open Function Filter
open scoped Fin.CommRing Topology Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {a : ℕ}
  {α : Additive North.GQ →+ Fin (p.val ^ (a+1))} (D : Model E p a α)
local notation "N₀" => p.val ^ (a+1)
local notation "B₀" => RelativeTwist.kernel (pow_succ p.val a)
local notation "A₀" => D.variety
local notation "S₀" => RelativeTwist.sel (B₀) E p α
local notation "S∞" => SAV.AbVar.SelInf (A₀) ℚ p.val
local notation "T" => SAV.Selmer.QpZp p.val
variable (K : Coef.Model p.val (p.val ^ (a+1))) (odd : 3 ≤ p.val)
local notation "J" => K.A
local notation "C" => K.C
local notation "M₀" => RelativeTwist.selModule E p a α K

@[instance_reducible] def selModule (odd : 3 ≤ p.val) : Module J (S∞) :=
  letI := M₀
  (D.selmerEquiv odd).module J

@[instance_reducible] def dualModule (odd : 3 ≤ p.val) : Module J ((S∞) →+ T) :=
  letI := D.selModule K odd
  Characters.contragredient p.val J (S∞)

def selLinear :
    letI := M₀
    letI := D.selModule K odd
    (S∞) ≃ₗ[J] (S₀) :=
  letI := M₀
  (D.selmerEquiv odd).linearEquiv J

theorem dual_apply (r : J) (f : (S∞) →+ T) (x : S∞) :
    letI := D.selModule K odd
    letI := D.dualModule K odd
    (r • f) x = f (star r • x) := rfl

def dualEquiv :
    letI := M₀
    letI := Characters.contragredient p.val J (S₀)
    letI := D.dualModule K odd
    ((S₀) →+ T) ≃ₗ[J] ((S∞) →+ T) := by
  letI := M₀
  letI := D.selModule K odd
  letI := Characters.contragredient p.val J (S₀)
  letI := D.dualModule K odd
  let e := D.selLinear K odd
  exact {
    toFun := fun f => f.comp e.toAddEquiv.toAddMonoidHom
    invFun := fun f => f.comp e.symm.toAddEquiv.toAddMonoidHom
    left_inv := fun f => DFunLike.ext _ _ fun x => congrArg f (e.apply_symm_apply x)
    right_inv := fun f => DFunLike.ext _ _ fun x => congrArg f (e.symm_apply_apply x)
    map_add' := fun _ _ => rfl
    map_smul' := fun r f => DFunLike.ext _ _ fun x => congrArg f (map_smul e (star r) x).symm }

theorem dualEquiv_apply (f : (S₀) →+ T) (x : S∞) :
    letI := M₀
    letI := Characters.contragredient p.val J (S₀)
    letI := D.dualModule K odd
    D.dualEquiv K odd f x = f (D.selmerEquiv odd x) := rfl

theorem padic (ι : ℤ_[p] →+* J) (x : ℤ_[p]) (f : (S∞) →+ T) :
    letI := D.dualModule K odd
    ι x • f = x • f := by
  let := M₀
  let := D.selModule K odd
  apply Characters.padic_action p.val ι _ x f
  exact (A₀).torsion_selInf ℚ p.val

theorem sel_root (x : S∞) :
    letI := D.selModule K odd
    (C).u • x = D.rotation x := by
  let := M₀
  let := D.selModule K odd
  apply (D.selLinear K odd).injective
  rw [map_smul,RelativeTwist.scalar_root]
  exact (D.selmerEquiv_rotation odd x).symm

theorem sel_inverse (x : S∞) :
    letI := D.selModule K odd
    star (C).u • x = D.rotation.symm x := by
  let := D.selModule K odd
  apply D.rotation.injective
  rw [← D.sel_root K odd,← mul_smul,(C).unitary,one_smul,
    D.rotation.apply_symm_apply]

theorem dual_root (f : (S∞) →+ T) (x : S∞) :
    letI := D.dualModule K odd
    ((C).u • f) x = f (D.rotation.symm x) := by
  let := D.selModule K odd
  let := D.dualModule K odd
  rw [D.dual_apply K odd,D.sel_inverse K odd]

theorem dual_separated :
    letI := D.dualModule K odd
    Adic.Separates (C).π ((S∞) →+ T) :=
  letI := D.dualModule K odd
  Characters.periodic_separated p.val a K _ ((A₀).torsion_selInf ℚ p.val)

include odd in
theorem dual_unique (L : Module J ((S∞) →+ T))
    (h : letI := L; ∀ (f : (S∞) →+ T) (x : S∞), ((C).u • f) x = f (D.rotation.symm x)) :
    L = D.dualModule K odd := by
  apply Adic.unique (C) ((C).digits ZMod.intCast_surjective) L _ (D.dual_separated K odd)
  intro f
  exact DFunLike.ext _ _ fun x => (h f x).trans (D.dual_root K odd f x).symm

end ECPoints.Global.RelativeVariety.Model

#print axioms ECPoints.Global.RelativeVariety.Model.dualEquiv
#print axioms ECPoints.Global.RelativeVariety.Model.padic
#print axioms ECPoints.Global.RelativeVariety.Model.dual_root
#print axioms ECPoints.Global.RelativeVariety.Model.dual_unique
