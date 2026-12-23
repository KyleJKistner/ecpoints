-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import MRField.Release.MRGeometry.Xu.DivisionGalois
import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.Rational
import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.TateProducts

/-! # Tate modules of a geometric fiber and its test scheme -/

open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison

namespace MumfordTateAbelian.DivisionTorsor

noncomputable section

variable {k : Type} [Field k] {g : ℕ} {S : Scheme.{0}}
variable (A : AbelianScheme g S) (b : Sp k ⟶ S) (q : ℕ) [Fact q.Prime]

private abbrev fiberTest := Over.mk (𝟙 (Sp k))

/-- The integral Tate module of the geometric fiber is the Tate module of the
original abelian scheme evaluated on the geometric test scheme. -/
def geometricTateEquiv : Add.schemeTateModule (A.pullback b).scheme fiberTest q ≃ₗ[ℤ_[q]]
    Add.schemeTateModule A.scheme (Over.mk b) q :=
  TateProducts.Tate.mapEquiv q (geometricPointsEquiv A b).toAdditive

/-- The rational Tate modules of the two presentations of the geometric points. -/
def geometricRationalTateEquiv :
    Rational.rationalTateModule (A.pullback b).scheme fiberTest q ≃ₗ[ℚ_[q]]
      Rational.rationalTateModule A.scheme (Over.mk b) q :=
  LinearEquiv.baseChange ℤ_[q] ℚ_[q] _ _ (geometricTateEquiv A b q)

variable (u : Sp k ≅ Sp k) (hu : u.hom ≫ b = b)

/-- On the Tate module of the original scheme, transport of the fiber is
precomposition by the inverse base automorphism. -/
theorem geometricTateEquiv_baseAutomorphism (t : Add.schemeTateModule (A.pullback b).scheme fiberTest q) :
    geometricTateEquiv A b q (Add.Tate.map q (baseAutomorphismPoints A b u hu).toAdditive t) =
      Add.Tate.map q (A.pointsPullback (inverseTestAutomorphism b u hu)).toAdditive
        (geometricTateEquiv A b q t) := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  apply Additive.toMul.injective
  exact geometricPointsEquiv_baseAutomorphism A b u hu (t.val n).val.toMul

/-- On the rational Tate module, the same inverse transition acts by scalar extension. -/
theorem geometricRationalTateEquiv_baseAutomorphism
    (t : Rational.rationalTateModule (A.pullback b).scheme fiberTest q) :
    geometricRationalTateEquiv A b q
        ((Add.Tate.map q (baseAutomorphismPoints A b u hu).toAdditive).baseChange ℚ_[q] t) =
      (Add.Tate.map q (A.pointsPullback (inverseTestAutomorphism b u hu)).toAdditive).baseChange ℚ_[q]
        (geometricRationalTateEquiv A b q t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    simp only [geometricRationalTateEquiv, LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
      geometricTateEquiv_baseAutomorphism]

end
end MumfordTateAbelian.DivisionTorsor
