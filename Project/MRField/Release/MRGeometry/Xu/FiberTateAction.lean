-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import MRField.Release.MRGeometry.Xu.DivisionRational
import MRField.Release.MRGeometry.Xu.FiberTate

/-! # The contragredient action on geometric étale cohomology -/

open CategoryTheory AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Deep
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison

namespace MumfordTateAbelian

noncomputable section

set_option Elab.async false

open DivisionTorsor

section Fiber

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {S : Scheme.{0}} {g : ℕ} (A : AbelianScheme g S)
variable (b : Sp k ⟶ S) (p : ℕ) [Fact p.Prime]
variable (σ : Sp k ≅ Sp k) (h : σ.hom ≫ b = b)
variable (s : k →+* ℂ) [ArtinKit]

private abbrev fiberGaloisAction :=
  (Add.Tate.map p (baseAutomorphismPoints A b σ h).toAdditive).baseChange ℚ_[p]

/-- The rational Tate action induced by the inverse automorphism of the test scheme. -/
abbrev rationalTateTestAutomorphism :
    Rational.rationalTateModule A.scheme (Over.mk b) p →ₗ[ℚ_[p]]
      Rational.rationalTateModule A.scheme (Over.mk b) p :=
  (Add.Tate.map p (A.pointsPullback (inverseTestAutomorphism b σ h)).toAdditive).baseChange ℚ_[p]

omit [CharZero k] [IsAlgClosed k] [ArtinKit] in
private theorem inverseTransport
    (t : Rational.rationalTateModule A.scheme (Over.mk b) p) :
    fiberGaloisAction A b p σ h ((geometricRationalTateEquiv A b p).symm t) =
      (geometricRationalTateEquiv A b p).symm (rationalTateTestAutomorphism A b p σ h t) := by
  let v := geometricRationalTateEquiv A b p
  apply v.injective
  calc
    v (fiberGaloisAction A b p σ h (v.symm t)) =
        rationalTateTestAutomorphism A b p σ h (v (v.symm t)) :=
      geometricRationalTateEquiv_baseAutomorphism A b p σ h (v.symm t)
    _ = rationalTateTestAutomorphism A b p σ h t :=
      congrArg (rationalTateTestAutomorphism A b p σ h) (v.apply_symm_apply t)
    _ = v (v.symm (rationalTateTestAutomorphism A b p σ h t)) := (v.apply_symm_apply _).symm

set_option maxHeartbeats 800000 in
private theorem evaluationTransport
    (x : Et.cohomQ (A.pullback b).scheme.left p 1)
    (t : Rational.rationalTateModule A.scheme (Over.mk b) p) :
    let v := geometricRationalTateEquiv A b p
    let ψ := rationalDivisionDual (A.pullback b) p s
    ψ (Et.pullQ p 1 (baseAutomorphismMap A b σ h) x) (v.symm t) =
      ψ x (v.symm (rationalTateTestAutomorphism A b p σ h t)) := by
  let v := geometricRationalTateEquiv A b p
  let ψ := rationalDivisionDual (A.pullback b) p s
  change ψ (Et.pullQ p 1 (baseAutomorphismMap A b σ h) x) (v.symm t) =
    ψ x (v.symm (rationalTateTestAutomorphism A b p σ h t))
  calc
    _ = ψ x (fiberGaloisAction A b p σ h (v.symm t)) :=
      rationalDivisionDual_baseAutomorphism p s A b σ h x (v.symm t)
    _ = _ := congrArg (fun z => ψ x z) (inverseTransport A b p σ h t)


/-- The rational étale duality of a geometric fiber, with Tate points read over the base test scheme. -/
def fiberEtaleDual : Et.cohomQ (A.pullback b).scheme.left p 1 ≃ₗ[ℚ_[p]]
    Module.Dual ℚ_[p] (Rational.rationalTateModule A.scheme (Over.mk b) p) :=
  (rationalDivisionDual (A.pullback b) p s).trans
    (Module.Dual.congr (geometricRationalTateEquiv A b p))

omit [CharZero k] [IsAlgClosed k] [ArtinKit] in
private theorem transport_dual {R U V : Type*} [CommSemiring R]
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
    (v : U ≃ₗ[R] V) (q : V ≃ₗ[R] V) (a c : Dual R U)
    (h : ∀ t, a (v.symm t) = c (v.symm (q t))) :
    Module.Dual.congr v a = q.dualMap (Module.Dual.congr v c) := by
  exact LinearMap.ext h

set_option maxHeartbeats 550000 in
/-- Pullback by a base automorphism acts contragrediently on the geometric Tate dual. -/
theorem fiberEtaleDual_baseAutomorphism
    (q : Rational.rationalTateModule A.scheme (Over.mk b) p ≃ₗ[ℚ_[p]]
      Rational.rationalTateModule A.scheme (Over.mk b) p)
    (hq : ∀ t, rationalTateTestAutomorphism A b p σ h t = q t)
    (x : Et.cohomQ (A.pullback b).scheme.left p 1) :
    fiberEtaleDual A b p s (Et.pullQ p 1 (baseAutomorphismMap A b σ h) x) =
      q.dualMap (fiberEtaleDual A b p s x) := by
  let v := geometricRationalTateEquiv A b p
  let ψ := rationalDivisionDual (A.pullback b) p s
  unfold fiberEtaleDual
  simp only [LinearEquiv.trans_apply]
  apply transport_dual
  intro t
  exact (evaluationTransport A b p σ h s x t).trans
    (congrArg (fun z => ψ x (v.symm z)) (hq t))

end Fiber

end
end MumfordTateAbelian
