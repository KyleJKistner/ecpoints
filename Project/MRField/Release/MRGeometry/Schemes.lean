import MRField.Release.ScoutAbVar
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension

/-! # The same abelian variety in the ShaAV and AbelianScheme libraries

The Lie dimension supplies the relative dimension. Keep the original
scheme over the field and its original group object, so pullback of a
point needs no transport along a scheme isomorphism.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 625000
set_option maxRecDepth 5800
namespace MRGeometry
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence MRScout.Abelian
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
variable {k : Type} [Field k] (A : SAV.AbVar k)

abbrev dimension := (group A).dim

theorem smooth_dimension : SmoothOfRelativeDimension (dimension A) A.sch.hom := by
  let h := (abVar A).toGood
  have := h.smooth
  have := h.geo
  have := GeometricallyConnected.connectedSpace_of_subsingleton (group A).alg.π
  change SmoothOfRelativeDimension (group A).dim (group A).alg.π
  refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨h.smooth,fun x => ?_⟩
  exact_mod_cast ((group A).alg.π.rdim_eq_dim x).trans h.topologicalKrullDim

def scheme : AbelianScheme (dimension A) (Sp k) where
  scheme := A.sch
  group := A.group
  commutative := inferInstance
  proper := A.proper
  smoothDimension := smooth_dimension A
  connected := (abVar A).toGood.geo

theorem same_scheme : (scheme A).scheme = A.sch := rfl
theorem same_group : (scheme A).group = A.group := rfl

variable {R T : Type} [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]

def points (R : Type) [CommRing R] [Algebra k R] :
    A.Point R ≃+ Additive ((scheme A).Points (SAV.spec k R)) :=
  AddEquiv.refl _

theorem pullback (f : R →ₐ[k] T) (x : A.Point R) :
    ((points A T) (A.map f x)).toMul =
      (scheme A).pointsPullback (SAV.specMap f) ((points A R) x).toMul :=
  rfl

end MRGeometry
#print axioms MRGeometry.smooth_dimension
#print axioms MRGeometry.scheme
#print axioms MRGeometry.same_scheme
#print axioms MRGeometry.same_group
#print axioms MRGeometry.pullback
