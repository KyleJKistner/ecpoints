import Bridge.ProcyclicPowerModel
import Bridge.LocalLift
import Bridge.RelativeSelmer

/-!
# Global and local Galois actions of the scheme twist

The global and local actions use the same maps between algebraic
closures as the SAV localization. At a finite prime the vanishing of
the Weil–Châtelet class is the principal-cocycle condition in all
geometric tuples, with the specified pullback sign.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 940000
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
local notation "T₀" => RelativeTwist.torsion (B₀) E p
local notation "V₀" => RelativeTwist.Tuples (B₀) (Tate.Geom E)
local notation "H₀" => RelativeTwist.rep (B₀) E p α
def globalPoints : (A₀).Point (AlgebraicClosure ℚ) ≃+ V₀ := D.points (RingHom.id North.QB)

theorem global_action (g : North.GQ) (x : (A₀).Point (AlgebraicClosure ℚ)) :
    D.globalPoints ((A₀).act g x) = RelativeTwist.action (B₀) (Tate.act E) α g (D.globalPoints x) :=
  Subtype.ext (funext fun i => by
    rw [RelativeTwist.action_apply]
    exact D.natural (RingHom.id North.QB) (RingHom.id North.QB)
      (SAV.galHom ℚ g) g (fun _ => rfl) x i)

variable (q : Nat.Primes)

def localPoints : (A₀).Point (AlgebraicClosure ℚ_[q]) ≃+
    RelativeTwist.Tuples (B₀) (Curve.localGeom E q) := D.points (North.via q)

local notation "U₀" => RelativeTwist.localAction (B₀) E α q

theorem local_action (g : North.GLoc q) (x : (A₀).Point (AlgebraicClosure ℚ_[q])) :
    D.localPoints q ((A₀).act (K := ℚ_[q]) g x) = (U₀) g (D.localPoints q x) :=
  Subtype.ext (funext fun i => by
    rw [RelativeTwist.localAction,RelativeTwist.action_apply]
    exact D.natural (North.via q) (North.via q)
      (SAV.galHom ℚ g) (North.loc q g) (fun x => (North.via_loc q g x).symm) x i)


theorem localize (x : (A₀).Point (AlgebraicClosure ℚ)) :
    D.localPoints q ((A₀).map (Curve.savLift q).top x) =
      RelativeTwist.atPlace (B₀) E q (D.globalPoints x) := by
  apply Subtype.ext
  funext i
  have h := D.natural (RingHom.id North.QB) (North.via q) (Curve.savLift q).top
    1 (fun _ => rfl) x i
  rw [show Additive.ofMul (1 : North.GQ) = 0 from rfl,map_zero,sub_zero] at h
  exact h

theorem localize_z (z : (A₀).Z ℚ) (g : North.GLoc q) :
    D.localPoints q (((A₀).resZ (Curve.savLift q) z).val g) =
      RelativeTwist.atPlace (B₀) E q (D.globalPoints (z.val (North.loc q g))) := by
  change D.localPoints q ((A₀).map (Curve.savLift q).top
    (z.val ((Curve.savLift q).res g))) = _
  rw [Curve.sav_loc,D.localize]

theorem local_zero (z : (A₀).Z ℚ) :
    (A₀).res (Curve.savLift q) ((A₀).mkClass ℚ z) = 0 ↔
      Principal (U₀) (fun g => RelativeTwist.atPlace (B₀) E q (D.globalPoints (z.val (North.loc q g)))) := by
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

end ECPoints.Global.RelativeVariety.Model

#print axioms ECPoints.Global.RelativeVariety.Model.global_action
#print axioms ECPoints.Global.RelativeVariety.Model.local_action
#print axioms ECPoints.Global.RelativeVariety.Model.localize
#print axioms ECPoints.Global.RelativeVariety.Model.local_zero
