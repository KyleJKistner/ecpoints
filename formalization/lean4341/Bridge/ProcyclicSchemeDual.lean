import Bridge.ProcyclicSchemeLimit
import Bridge.NorthIntegral
import Mathlib.Algebra.Module.TransferInstance

/-!
# The cyclotomic character module of the geometric twist

The action on the Selmer group is transported from the signed tuple
action. On a character f the scalar r acts by precomposition with
the conjugate of r. In particular this determines the action beyond
its underlying additive group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 320000

namespace ECPoints.Global.CyclotomicVariety.Model
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Global.NorthBridge.Signed
open ECPoints.PadicChart
open Selmer Selmer.Primitive Selmer.Bar Selmer.FibreSubgroup
open Selmer.SwitchRing.Frame.Arithmetic KummerPreimage
open Function Filter
open scoped Fin.CommRing Topology Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {α : Additive North.GQ →+ Fin p.val} (D : Model E p α)
local notation "A₀" => D.variety
local notation "T₀" => absolutePrimary E p
local notation "V₀" => absoluteTuples E p
variable {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
local notation "M₀" => absoluteModule E p C
local notation "H₀" => absoluteRep E p C α

local notation "F₀" => H1 (H₀) (𝓝)
local notation "S₀" => absoluteSelWith E p C α
variable (n : ℕ)
local notation "Z₁" => SAV.AbVar.Zn (A₀) ℚ (p.val ^ n)
local notation "H₁" => SAV.AbVar.Hn (A₀) ℚ (p.val ^ n)
local notation "S₁" => SAV.AbVar.Sel (A₀) ℚ (p.val ^ n)

variable (odd : 3 ≤ p.val)
local notation "S∞" => SAV.AbVar.SelInf (A₀) ℚ p.val


local notation "T" => SAV.Selmer.QpZp p.val

@[instance_reducible] def selModule (odd : 3 ≤ p.val) : Module J (S∞) :=
  letI := M₀
  (D.selmerEquiv C odd).module J

@[instance_reducible] def dualModule (odd : 3 ≤ p.val) : Module J ((S∞) →+ T) :=
  letI := D.selModule C odd
  Characters.contragredient p.val J (S∞)

def selLinear :
    letI := M₀
    letI := D.selModule C odd
    (S∞) ≃ₗ[J] (S₀) :=
  letI := M₀
  (D.selmerEquiv C odd).linearEquiv J

theorem dual_apply (r : J) (f : (S∞) →+ T) (x : S∞) :
    letI := D.selModule C odd
    letI := D.dualModule C odd
    (r • f) x = f (star r • x) := rfl

def dualEquiv :
    letI := M₀
    letI := Characters.contragredient p.val J (S₀)
    letI := D.dualModule C odd
    ((S₀) →+ T) ≃ₗ[J] ((S∞) →+ T) := by
  letI := M₀
  letI := D.selModule C odd
  letI := Characters.contragredient p.val J (S₀)
  letI := D.dualModule C odd
  let e := D.selLinear C odd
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
    letI := D.dualModule C odd
    D.dualEquiv C odd f x = f (D.selmerEquiv C odd x) := rfl

theorem padic (ι : ℤ_[p] →+* J) (x : ℤ_[p]) (f : (S∞) →+ T) :
    letI := D.dualModule C odd
    ι x • f = x • f := by
  let := M₀
  let := D.selModule C odd
  apply Characters.padic_action p.val ι _ x f
  intro a
  obtain ⟨k,hk⟩ := absolute_sel_p_primary E p C α (D.selmerEquiv C odd a)
  exact ⟨k,(D.selmerEquiv C odd).injective (by rw [map_nsmul,hk,map_zero])⟩

theorem integral {d : ℕ} (Y : Matrix (Fin d) (Fin d) (Coef.prime p.val).A)
    (h : Identifies E p α Y) (odd : 3 ≤ p.val) :
    letI := D.dualModule (Coef.prime p.val).C odd
    Nonempty (Normalize.Coker Y ≃ₗ[(Coef.prime p.val).A] ((S∞) →+ T)) := by
  let K := Coef.prime p.val
  let := absoluteModule E p K.C
  let := Characters.contragredient p.val K.A (absoluteSel E p α)
  let := D.dualModule K.C odd
  obtain ⟨e⟩ := h
  exact ⟨e.trans (D.dualEquiv K.C odd)⟩

end ECPoints.Global.CyclotomicVariety.Model

#print axioms ECPoints.Global.CyclotomicVariety.Model.dualEquiv
#print axioms ECPoints.Global.CyclotomicVariety.Model.padic
#print axioms ECPoints.Global.CyclotomicVariety.Model.integral
