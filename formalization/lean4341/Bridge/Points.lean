import Bridge.Variety
import OAI.NumberTheory.ShaAV.Statement.H1

/-!
# Naturality on points

The same field embeddings are used in the definitions of the two
Galois actions. We check the square on every field extension, including
the point at infinity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace ECPoints.Curve
open OAI.NumberTheory.Transcendence Modularity
open OAI.NumberTheory.RankCircuits.XL.Reef
open AlgebraicGeometry CategoryTheory SAV

variable {k K L : Type} [Field k] [Field K] [Field L]

def affine (C : EC K) : C.Pt ≃+ Pt C.toWeierstrassCurve := C.affineEquiv

theorem affine_map (C : EC K) (f : K →+* L) (P : C.Pt) :
    affine (C.map f) (P.map f) = Pt.map f rfl (affine C P) := by
  induction P using EC.Pt.casesField with
  | zero => rw [EC.Pt.map_zero, map_zero, map_zero, map_zero]; rfl
  | aff x y h =>
    have ha := C.isAff_aff x y h
    have hb := ha.map f
    change (C.map f).affineEquiv _ = Pt.map f rfl (C.affineEquiv _)
    rw [C.affineEquiv_aff, ← hb.aff, EC.affineEquiv_aff]
    change Pt.ofNS (E := C.toWeierstrassCurve.map f)
        (WeierstrassCurve.Affine.equation_iff_nonsingular.mp hb.eqn) =
      Pt.map f rfl (Pt.ofNS (E := C.toWeierstrassCurve)
        (WeierstrassCurve.Affine.equation_iff_nonsingular.mp h))
    apply Pt.ext
    · rw [Pt.map_eq_zero]
      exact iff_of_false (Pt.ofNS_ne _) (Pt.ofNS_ne _)
    · rw [Pt.x_map]
      exact (ha.x_map f).trans (congrArg f (C.x_aff ..))
    · rw [Pt.y_map]
      exact (ha.y_map f).trans (congrArg f (C.y_aff ..))

variable (E : WeierstrassCurve k) [E.IsElliptic]

def coords (i : k →+* K) :
    (model E).agp.pt (Sp.pt i) ≃+ Pt (E.map i) :=
  ((model E).agpPoints i).trans (affine ((model E).map i))

theorem coords_map {i : k →+* K} {l : k →+* L} (f : K →+* L)
    (e : f.comp i = l) (x : (model E).agp.pt (Sp.pt i))
    (y : (model E).agp.pt (Sp.pt l)) (hy : y.val = x.val.map f) :
    coords E l y = Pt.map f (congrArg E.map e) (coords E i x) := by
  subst l
  have ey : y = (model E).agp.map f (Sp.pt_map ..) x := AGp.pt.ext hy
  rw [ey]
  change affine _ ((model E).agpPoints _ _) = _
  rw [EC.agpPoints_map]
  exact affine_map _ f ((model E).agpPoints _ x)

variable [Algebra k K] [Algebra k L]

theorem points_map (f : K →ₐ[k] L) (P : (variety E).Point K) :
    points E L ((variety E).map f P) =
      Pt.map f.toRingHom (congrArg E.map f.comp_algebraMap) (points E K P) :=
  coords_map E f.toRingHom f.comp_algebraMap (evaluate E K P)
    (evaluate E L ((variety E).map f P)) rfl

theorem points_act (σ : GK K) (P : (variety E).Point (AlgebraicClosure K)) :
    points E _ ((variety E).act σ P) =
      Pt.map (galHom k σ).toRingHom (congrArg E.map (galHom k σ).comp_algebraMap)
        (points E _ P) :=
  points_map E (galHom k σ) P

theorem points_onto_iff (f : K →ₐ[k] L) :
    Function.Surjective ((variety E).map f) ↔
      Function.Surjective (Pt.map (E := E.map (algebraMap k K))
        (B := E.map (algebraMap k L)) f.toRingHom (congrArg E.map f.comp_algebraMap)) := by
  constructor
  · intro h Q
    obtain ⟨P,rfl⟩ := (points E L).surjective Q
    obtain ⟨P,rfl⟩ := h P
    exact ⟨points E K P,(points_map E f P).symm⟩
  · intro h Q
    obtain ⟨P,hP⟩ := h (points E L Q)
    obtain ⟨P,rfl⟩ := (points E K).surjective P
    exact ⟨P,(points E L).injective ((points_map E f P).trans hP)⟩

theorem points_rank :
    Module.rank ℤ ((variety E).Point K) = Module.rank ℤ (Pt (E.map (algebraMap k K))) :=
  (points E K).toIntLinearEquiv.rank_eq

theorem points_finrank :
    Module.finrank ℤ ((variety E).Point K) = Module.finrank ℤ (Pt (E.map (algebraMap k K))) :=
  (points E K).toIntLinearEquiv.finrank_eq

end ECPoints.Curve
#print axioms ECPoints.Curve.points_map
#print axioms ECPoints.Curve.points_act
#print axioms ECPoints.Curve.points_onto_iff
#print axioms ECPoints.Curve.points_rank
#print axioms ECPoints.Curve.points_finrank
