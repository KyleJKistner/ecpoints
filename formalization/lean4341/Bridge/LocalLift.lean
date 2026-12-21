import Bridge.ArchiveH1
import Bridge.CurveKummer

/-!
# Matching the two restriction maps at a finite prime

Take as lift in SAV the fixed embedding used in the residual
representation. On geometric points, localization then agrees with
the local embedding used in the theta calculation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5400
namespace ECPoints.Curve
open SAV Function
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive Bar FibreSubgroup
open scoped Topology ECPoints.Tate
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)

def savLift : Lift ℚ ℚ ℚ_[q] where
  base := Algebra.ofId ℚ _
  top := (via q).toRatAlgHom
  comm x := by
    exact DFunLike.congr_fun
      (Subsingleton.elim (((via q).toRatAlgHom).toRingHom.comp
        (algebraMap ℚ (AlgebraicClosure ℚ))) ((algebraMap ℚ_[q] (AlgebraicClosure ℚ_[q])).comp
          (Algebra.ofId ℚ ℚ_[q]).toRingHom)) x

theorem sav_loc (g : GLoc q) : (savLift q).res g = loc q g := by
  ext x
  exact (via q).injective (((savLift q).res_spec g x).trans (via_loc q g x).symm)

def savGeometric : (variety E).Point (AlgebraicClosure ℚ_[q]) ≃+ localGeom E q :=
  points E (AlgebraicClosure ℚ_[q])

theorem sav_action (g : GLoc q) (P : (variety E).Point (AlgebraicClosure ℚ_[q])) :
    savGeometric E q ((variety E).act (K := ℚ_[q]) g P) =
    localAction E q g (savGeometric E q P) :=
  points_act E (K := ℚ_[q]) g P

theorem sav_point (v : Leaf p) :
    savGeometric E q ((variety E).map (savLift q).top (residualPoint E p v)) =
      localEmbed E p q v := by
  have e : compare E (residualPoint E p v) = ((Tate.data E p).first v).val :=
    congrArg Subtype.val ((residue E p).apply_symm_apply ((Tate.data E p).first v))
  have t := points_map E (savLift q).top (residualPoint E p v)
  change _ = Pt.act (via q) (compare E (residualPoint E p v)) at t
  rw [e] at t
  exact t

theorem sav_local_rep (x : Record.Cycle E p) (g : GLoc q) :
    savGeometric E q (((variety E).resZ (savLift q) (savCycle E p x)).val g) =
      localEmbed E p q (x.val (loc q g)) := by
  have e : (savLift q).res g = loc q g := sav_loc q g
  change savGeometric E q ((variety E).map (savLift q).top
    (residualPoint E p (x.val ((savLift q).res g)))) = _
  rw [e]
  exact sav_point E p q _

theorem sav_local_zero (x : Record.Cycle E p) :
    (variety E).res (savLift q) ((variety E).mkClass ℚ (savCycle E p x)) = 0 ↔
      KummerPreimage.Principal (localAction E q)
        (localEmbed E p q ∘ (fun g => x.val (loc q g))) := by
  rw [AbVar.res_mkClass,AbVar.mkClass_eq_zero]
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨savGeometric E q P,funext fun g => ?_⟩
    change localAction E q g (savGeometric E q P) - savGeometric E q P = _
    erw [← sav_action E q g P,← map_sub]
    exact (congrArg (savGeometric E q) (congrFun (congrArg Subtype.val hP) g)).trans
      (sav_local_rep E p q x g)
  · rintro ⟨Q,hQ⟩
    obtain ⟨P,rfl⟩ := (savGeometric E q).surjective Q
    refine ⟨P,Subtype.ext ?_⟩
    funext g
    apply (savGeometric E q).injective
    erw [AbVar.d_apply,map_sub,sav_action E q g P,sav_local_rep E p q x g]
    exact congrFun hQ g

end ECPoints.Curve
#print axioms ECPoints.Curve.sav_local_zero
