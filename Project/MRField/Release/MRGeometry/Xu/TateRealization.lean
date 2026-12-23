-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import MRField.Release.MRGeometry.Xu.CellGalois
import MRField.Release.MRGeometry.Xu.DivisionRational
import MRField.Release.MRGeometry.Xu.FiberTate
import OAI.NumberTheory.Transcendence.Arith.Relative
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans

/-! # The Tate realization of the abelian variety cell -/

open CategoryTheory AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison
open scoped TensorProduct OAI.NumberTheory.Transcendence.MumfordTate

namespace MumfordTateAbelian

noncomputable section

variable {K : IntermediateField ℚ ℂ} [NumberField K] {g : ℕ}

/-- The embedding of the number field defining the complex analytification. -/
abbrev complexEmbedding (K : IntermediateField ℚ ℂ) : K →+* ℂ := algebraMap K ℂ

/-- The copy of the algebraic closure inside the chosen complex field. -/
theorem algebraicEmbedding (K : IntermediateField ℚ ℂ) [NumberField K] :
    LandsIn (complexEmbedding K) qbar := LandsIn.qbar_of_nf LandsIn.val

abbrev geometricTest (K : IntermediateField ℚ ℂ) [NumberField K] : Over (Sp K) :=
  Over.mk (Sp.map (algebraicEmbedding K).lift)

/-- Singular Betti cohomology in degree one, using the single-scheme model. -/
abbrev Betti (A : AbelianScheme g (Sp K)) := (cell A).HB (Sp.pt (complexEmbedding K)) ℚ 1

/-- The usual adic étale cohomology of `A` after base change to `qbar`. -/
abbrev EtaleH1 (A : AbelianScheme g (Sp K)) (ℓ : Nat.Primes) :=
  ((cell A).bch (Sp.map (algebraicEmbedding K).lift)).ET ℓ 1

/-- The inverse limit of `A[ℓ^m](qbar)` along multiplication by `ℓ`. -/
abbrev TateModule (A : AbelianScheme g (Sp K)) (ℓ : Nat.Primes) :=
  Add.schemeTateModule A.scheme (geometricTest K) ℓ

/-- The rational Tate module `ℚ_ℓ ⊗[ℤ_ℓ] T_ℓ(A)`. -/
abbrev RationalTate (A : AbelianScheme g (Sp K)) (ℓ : Nat.Primes) :=
  Rational.rationalTateModule A.scheme (geometricTest K) ℓ

/-- An automorphism of `qbar` over `K` acts on points by precomposition with its spectrum map. -/
def galoisTestMap (σ : GK K) : geometricTest K ⟶ geometricTest K :=
  Over.homMk (Sp.map σ.val.toAlgHom.toRingHom) (by
    change Sp.map σ.val.toAlgHom.toRingHom ≫ Sp.map (algebraicEmbedding K).lift =
      Sp.map (algebraicEmbedding K).lift
    rw [← Sp.map_comp, LandsIn.gal (algebraicEmbedding K) σ LandsIn.val])

lemma galoisTestMap_mul (σ τ : GK K) :
    galoisTestMap (σ * τ) = galoisTestMap σ ≫ galoisTestMap τ := by
  apply CostructuredArrow.hom_ext _ _
  exact Sp.map_comp σ.val.toAlgHom.toRingHom τ.val.toAlgHom.toRingHom

lemma galoisTestMap_one : galoisTestMap (1 : GK K) = 𝟙 (geometricTest K) := by
  apply CostructuredArrow.hom_ext _ _
  exact Sp.map_id

/-- The action on geometric points and its inverse, expressed multiplicatively. -/
def galoisOnPoints (A : AbelianScheme g (Sp K)) (σ : GK K) :
    A.Points (geometricTest K) ≃* A.Points (geometricTest K) where
  toFun := A.pointsPullback (galoisTestMap σ)
  invFun := A.pointsPullback (galoisTestMap σ⁻¹)
  map_mul' := (A.pointsPullback (galoisTestMap σ)).map_mul
  left_inv x := by
    simp only [AbelianScheme.pointsPullback_apply, ← Category.assoc, ← galoisTestMap_mul,
      inv_mul_cancel, galoisTestMap_one, Category.id_comp]
  right_inv x := by
    simp only [AbelianScheme.pointsPullback_apply, ← Category.assoc, ← galoisTestMap_mul,
      mul_inv_cancel, galoisTestMap_one, Category.id_comp]

/-- The Tate representation acts on every torsion level and then extends scalars. -/
def tateAction (A : AbelianScheme g (Sp K)) (ℓ : Nat.Primes) (σ : GK K) :
    RationalTate A ℓ ≃ₗ[ℚ_[ℓ]] RationalTate A ℓ :=
  LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
    (TateProducts.Tate.mapEquiv ℓ (galoisOnPoints A σ).toAdditive)

/-- Transport through the geometric cell and the division pairing yields the
usual identification of rational étale cohomology with the Tate dual. -/
def etaleTateDual [ArtinKit] (A : AbelianScheme g (Sp K)) (ℓ : Nat.Primes) :
    EtaleH1 A ℓ ≃ₗ[ℚ_[ℓ]] Module.Dual ℚ_[ℓ] (RationalTate A ℓ) :=
  let e := (algebraicEmbedding K).lift
  let b := Sp.map e
  (cellSchemeEtale A e ℓ 1).trans
    ((DivisionTorsor.rationalDivisionDual (A.pullback b) ℓ (algebraMap qbar ℂ)).trans
      (Module.Dual.congr (DivisionTorsor.geometricRationalTateEquiv A b ℓ)))

/-- Scalar extension of the Betti–étale comparison. -/
def bettiEtale [ArtinKit] (A : AbelianScheme g (Sp K)) (ℓ : Nat.Primes) :
    ℚ_[ℓ] ⊗[ℚ] Betti A ≃ₗ[ℚ_[ℓ]] EtaleH1 A ℓ :=
  ((cell A).isBC_geomEtLift (algebraicEmbedding K) ℓ 1).equiv

/-- The comparison from Betti cohomology to the Tate dual. -/
def comparison [ArtinKit] (A : AbelianScheme g (Sp K)) (ℓ : Nat.Primes) :
    ℚ_[ℓ] ⊗[ℚ] Betti A ≃ₗ[ℚ_[ℓ]] Module.Dual ℚ_[ℓ] (RationalTate A ℓ) :=
  (bettiEtale A ℓ).trans (etaleTateDual A ℓ)

end
end MumfordTateAbelian
