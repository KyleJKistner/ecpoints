import MRField.Release.MRGeometry.Schemes
import MRField.Release.ScoutGalois

/-! # Transfer geometric points without changing the Galois convention -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6100
namespace MRGeometry
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Groups MRScout.Fields

variable {k : Type} [Field k] (A : SAV.AbVar k)
    {R T : Type} [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]

def change (f : R ≃ₐ[k] T) : A.Point R ≃+ A.Point T where
  toFun := A.map f.toAlgHom
  invFun := A.map f.symm.toAlgHom
  left_inv x := by
    rw [← A.map_comp,show f.symm.toAlgHom.comp f.toAlgHom = AlgHom.id k R by
      ext t; exact f.symm_apply_apply t,A.map_id]
  right_inv x := by
    rw [← A.map_comp,show f.toAlgHom.comp f.symm.toAlgHom = AlgHom.id k T by
      ext t; exact f.apply_symm_apply t,A.map_id]
  map_add' := map_add _

attribute [local instance] MRScout.Fields.alg
variable {K : IntermediateField ℚ ℂ} [NumberField K] (B : SAV.AbVar K)

abbrev geometricPoints := Additive ((scheme B).Points (SAV.spec K qbar))

def transport : B.Point (AlgebraicClosure K) ≃+ geometricPoints B :=
  (change B (identification K)).trans (points B qbar)

def action (g : GK K) : geometricPoints B ≃+ geometricPoints B :=
  change B (fixedEquiv K g)

theorem on_points (g : GK K) (x : geometricPoints B) :
    (action B g x).toMul =
      (scheme B).pointsPullback (SAV.specMap (fixedEquiv K g).toAlgHom) x.toMul :=
  rfl

theorem intertwines (g : GK K) (x : B.Point (AlgebraicClosure K)) :
    transport B (B.act (absolute K g) x) = action B g (transport B x) := by
  change B.map (identification K).toAlgHom (B.map (SAV.galHom K (absolute K g)) x) =
    B.map (fixedEquiv K g).toAlgHom (B.map (identification K).toAlgHom x)
  rw [← B.map_comp,← B.map_comp]
  have h : (identification K).toAlgHom.comp (SAV.galHom K (absolute K g)) =
      (fixedEquiv K g).toAlgHom.comp (identification K).toAlgHom := by
    apply AlgHom.ext
    intro z
    exact transport_apply K g z
  rw [h]

end MRGeometry
#print axioms MRGeometry.transport
#print axioms MRGeometry.on_points
#print axioms MRGeometry.intertwines
