import Bridge.ProcyclicSchemeModel
import Bridge.LocalLift
import Bridge.ProcyclicAbsoluteSel

/-!
# Global and local Galois actions of the scheme twist

The global and local actions use the same maps between algebraic
closures as the SAV localization. At a finite prime the vanishing of
the Weil–Châtelet class is the principal-cocycle condition in all
geometric tuples, with the specified pullback sign.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 220000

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

def globalPoints : (A₀).Point (AlgebraicClosure ℚ) ≃+ V₀ := D.points (RingHom.id North.QB)

theorem global_action (g : North.GQ) (x : (A₀).Point (AlgebraicClosure ℚ)) :
    D.globalPoints ((A₀).act g x) = absoluteTwist E p α g (D.globalPoints x) :=
  Subtype.ext (funext fun i => D.natural (RingHom.id North.QB) (RingHom.id North.QB)
    (SAV.galHom ℚ g) g (fun _ => rfl) x i)

variable (q : Nat.Primes)

def localPoints : (A₀).Point (AlgebraicClosure ℚ_[q]) ≃+
    Tuples p.val (Curve.localGeom E q) := D.points (North.via q)

local notation "U₀" => Twist.localU E p q (absoluteChar p α q)

theorem local_action (g : North.GLoc q) (x : (A₀).Point (AlgebraicClosure ℚ_[q])) :
    D.localPoints q ((A₀).act (K := ℚ_[q]) g x) = (U₀) g (D.localPoints q x) :=
  Subtype.ext (funext fun i => D.natural (North.via q) (North.via q)
    (SAV.galHom ℚ g) (North.loc q g) (fun x => (North.via_loc q g x).symm) x i)


theorem localize (x : (A₀).Point (AlgebraicClosure ℚ)) :
    D.localPoints q ((A₀).map (Curve.savLift q).top x) =
      absoluteLocal E p q (D.globalPoints x) := by
  apply Subtype.ext
  funext i
  have h := D.natural (RingHom.id North.QB) (North.via q) (Curve.savLift q).top
    1 (fun _ => rfl) x i
  rw [show Additive.ofMul (1 : North.GQ) = 0 from rfl,map_zero,sub_zero] at h
  exact h

theorem localize_z (z : (A₀).Z ℚ) (g : North.GLoc q) :
    D.localPoints q (((A₀).resZ (Curve.savLift q) z).val g) =
      absoluteLocal E p q (D.globalPoints (z.val (North.loc q g))) := by
  change D.localPoints q ((A₀).map (Curve.savLift q).top
    (z.val ((Curve.savLift q).res g))) = _
  rw [Curve.sav_loc,D.localize]

theorem local_zero (z : (A₀).Z ℚ) :
    (A₀).res (Curve.savLift q) ((A₀).mkClass ℚ z) = 0 ↔
      Principal (U₀) (fun g => absoluteLocal E p q (D.globalPoints (z.val (North.loc q g)))) := by
  rw [SAV.AbVar.res_mkClass,SAV.AbVar.mkClass_eq_zero]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨D.localPoints q x,funext fun g => ?_⟩
    change (U₀) g (D.localPoints q x) - D.localPoints q x = _
    erw [← D.local_action q g x,← map_sub]
    exact (congrArg (D.localPoints q) (congrFun (congrArg Subtype.val hx) g)).trans
      (D.localize_z q z g)
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := (D.localPoints q).surjective y
    refine ⟨x,Subtype.ext ?_⟩
    funext g
    apply (D.localPoints q).injective
    erw [SAV.AbVar.d_apply,map_sub,D.local_action q g x,D.localize_z q z g]
    exact congrFun hy g

end ECPoints.Global.CyclotomicVariety.Model

#print axioms ECPoints.Global.CyclotomicVariety.Model.global_action
#print axioms ECPoints.Global.CyclotomicVariety.Model.local_action
#print axioms ECPoints.Global.CyclotomicVariety.Model.localize
#print axioms ECPoints.Global.CyclotomicVariety.Model.local_zero
