-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import MRField.Release.MRGeometry.Xu.DivisionAdic
import MRField.Release.MRGeometry.Xu.DivisionGalois
import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.GeometricLattice
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! # The rational étale comparison with the Tate dual -/

open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Deep
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison

namespace MumfordTateAbelian.DivisionTorsor

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {g : ℕ} (B : AbelianScheme g (Sp k)) (q : ℕ) [Fact q.Prime]
variable (s : k →+* ℂ) [ArtinKit]

private abbrev nativeTate := Add.schemeTateModule B.scheme (Over.mk (𝟙 (Sp k))) q
private abbrev rationalTate := Rational.rationalTateModule B.scheme (Over.mk (𝟙 (Sp k))) q

set_option maxHeartbeats 1500000 in
/-- The extension of the degree-one pairing to rational étale cohomology. -/
def rationalDivisionDual : Et.cohomQ B.scheme.left q 1 ≃ₗ[ℚ_[q]] Module.Dual ℚ_[q] (rationalTate B q) := by
  letI := GeometricLattice.geometricTate_finite B q
  letI := GeometricLattice.geometricTate_free B q
  exact (LinearEquiv.baseChange ℤ_[q] ℚ_[q] _ _ (integralDivisionDual B q s)).trans
    (TensorProduct.isBaseChange ℤ_[q] (nativeTate B q) ℚ_[q]).toDualBaseChange

set_option maxHeartbeats 1500000 in
/-- The rational pairing extends the integral pairing on pure tensors. -/
theorem rationalDivisionDual_tmul (a b : ℚ_[q]) (x : Et.cohomZ B.scheme.left q 1) (t : nativeTate B q) :
    rationalDivisionDual B q s (a ⊗ₜ[ℤ_[q]] x) (b ⊗ₜ[ℤ_[q]] t) =
      b * (a * algebraMap ℤ_[q] ℚ_[q] (integralDivisionDual B q s x t)) := by
  let := GeometricLattice.geometricTate_finite B q
  let := GeometricLattice.geometricTate_free B q
  have hb : b ⊗ₜ[ℤ_[q]] t = b • ((1 : ℚ_[q]) ⊗ₜ[ℤ_[q]] t) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hb, map_smul, smul_eq_mul]
  simp only [rationalDivisionDual, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  exact congrArg (b * ·) ((TensorProduct.isBaseChange ℤ_[q] (nativeTate B q) ℚ_[q]).toDualBaseChange_tmul a _ t)

section Transport

variable {S : Scheme.{0}} (A : AbelianScheme g S) (b : Sp k ⟶ S)
  (u : Sp k ≅ Sp k) (hu : u.hom ≫ b = b)

set_option maxHeartbeats 1500000 in
/-- The rational pairing is equivariant for pullback and the inverse transport
on division points. -/
theorem rationalDivisionDual_baseAutomorphism
    (x : Et.cohomQ (A.pullback b).scheme.left q 1) (t : rationalTate (A.pullback b) q) :
    rationalDivisionDual (A.pullback b) q s (Et.pullQ q 1 (baseAutomorphismMap A b u hu) x) t =
      rationalDivisionDual (A.pullback b) q s x
        ((Add.Tate.map q (baseAutomorphismPoints A b u hu).toAdditive).baseChange ℚ_[q] t) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a x =>
    induction t using TensorProduct.inductionOn with
    | add z t hz ht => simp only [map_add, hz, ht]
    | tmul d t =>
      change rationalDivisionDual (A.pullback b) q s
          ((Et.pullTower q 1 (baseAutomorphismMap A b u hu)).rat (a ⊗ₜ[ℤ_[q]] x)) (d ⊗ₜ[ℤ_[q]] t) = _
      rw [ATower.Hom.rat_tmul, LinearMap.baseChange_tmul, rationalDivisionDual_tmul,
        rationalDivisionDual_tmul, integralDivisionDual_baseAutomorphism]

end Transport

end
end MumfordTateAbelian.DivisionTorsor
