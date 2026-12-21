import OAI.NumberTheory.Transcendence.Modularity.EC.AV
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
import OAI.NumberTheory.ShaAV.Statement.AbVar
import OAI.NumberTheory.RankCircuits.XL.Reef.Transport

/-!
# One elliptic curve for both the Selmer and the Tate constructions

Realize any nonsingular Weierstrass equation over a field as an abelian
variety in the sense of SAV. Its points over any extension field are
additively equivalent to the concrete point group in the Tate construction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical
namespace ECPoints.Curve
open OAI.NumberTheory.Transcendence Modularity
open OAI.NumberTheory.RankCircuits.XL.Reef
open AlgebraicGeometry CategoryTheory SAV

variable {k : Type} [Field k] (E : WeierstrassCurve k) [E.IsElliptic]

def model : EC k := ⟨E⟩

def variety : AbVar k where
  sch := (model E).agp.over
  proper := (model E).av.proper
  integral := (model E).av.toGood.geomIntegral
  group := (model E).agp.overGrp

variable (R : Type) [CommRing R] [Algebra k R]

def evaluate :
    (variety E).Point R ≃+ (model E).agp.pt (Sp.pt (algebraMap k R)) where
  toFun P := (model E).agp.evalOver _ (Additive.toMul P)
  invFun x := Additive.ofMul (((model E).agp.evalOver _).symm x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' P Q := (model E).agp.evalOver_mul (Additive.toMul P) (Additive.toMul Q)

def projective :
    (variety E).Point R ≃+ ((model E).map (algebraMap k R)).Pt :=
  (evaluate E R).trans ((model E).agpPoints (algebraMap k R))

variable (K : Type) [Field K] [Algebra k K]

def points : (variety E).Point K ≃+ Pt (E.map (algebraMap k K)) :=
  (projective E K).trans (((model E).map (algebraMap k K)).affineEquiv)

end ECPoints.Curve

#print axioms ECPoints.Curve.variety
#print axioms ECPoints.Curve.points
