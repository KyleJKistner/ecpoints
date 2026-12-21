import Bridge.ProcyclicSchemeDual
import Bridge.ProcyclicSchemeSigns
import Bridge.IntegralAction

/-!
# A unique character action specified by the geometric deck map

The root acts on characters through the inverse of the actual deck
automorphism on Selmer classes. This identity determines every scalar,
including all completed scalars, with no topology assumed on a candidate.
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

theorem sel_root (x : S∞) :
    letI := D.selModule C odd
    C.u • x = D.rotation x := by
  let := M₀
  let := D.selModule C odd
  apply (D.selLinear C odd).injective
  rw [map_smul]
  exact (D.selmerEquiv_rotation C odd x).symm

theorem sel_inverse (x : S∞) :
    letI := D.selModule C odd
    star C.u • x = D.rotation.symm x := by
  let := M₀
  let := D.selModule C odd
  apply (D.selLinear C odd).injective
  rw [map_smul]
  exact (D.selmerEquiv_inverse C odd x).symm

theorem dual_root (f : (S∞) →+ T) (x : S∞) :
    letI := D.dualModule C odd
    (C.u • f) x = f (D.rotation.symm x) := by
  let := D.selModule C odd
  let := D.dualModule C odd
  rw [D.dual_apply C odd,D.sel_inverse C odd]

theorem dual_separated :
    letI := D.dualModule C odd
    Adic.Separates C.π ((S∞) →+ T) := by
  let := M₀
  let := D.selModule C odd
  apply Characters.separated p.val C
  intro x
  obtain ⟨k,hk⟩ := absolute_h1_primary E p C (H₀) (D.selmerEquiv C odd x).val
  refine ⟨k,(D.selLinear C odd).injective ?_⟩
  rw [map_smul,map_zero]
  exact Subtype.ext hk

include odd in
theorem dual_unique (L : Module J ((S∞) →+ T))
    (h : letI := L; ∀ (f : (S∞) →+ T) (x : S∞), (C.u • f) x = f (D.rotation.symm x)) :
    L = D.dualModule C odd := by
  apply Adic.unique C (C.digits (ZMod.intCast_surjective)) L _ (D.dual_separated C odd)
  intro f
  exact DFunLike.ext _ _ fun x => (h f x).trans (D.dual_root C odd f x).symm

end ECPoints.Global.CyclotomicVariety.Model

#print axioms ECPoints.Global.CyclotomicVariety.Model.dual_root
#print axioms ECPoints.Global.CyclotomicVariety.Model.dual_unique
