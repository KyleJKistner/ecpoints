import MRField.Release.QADualityCompare
import MRField.Release.QADualityModelFamily

/-!
# Comparing every element of the rational endomorphism algebra

The character-field action uses the same generator in the two models.
Geometric endomorphisms agree in the same integral marking. These facts
suffice to compare arbitrary sums of simple tensors and their products.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6600
namespace QADuality.Comparison
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open Matrix Groups MumfordTate MRScout.Abelian MRScout.Fields MRScout.Digits
open MRField Orbit QAInterp
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
variable (p a : ℕ) [hp : Fact p.Prime] (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A)
local notation "P" => A.Point (AlgebraicClosure K)
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Points p a (Geom A)
local notation "H" => LastStep p a
local notation "F" => Cyclo.L p a
local notation "O" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ζ" => Cyclo.zeta p a
local notation "ℓ" => prime p
local notation "f₀" => Adic.coord (prime p) e
local notation "ρ" => QAInterp.rep (pointAction A K) p a
local notation "B" => CategoryTheory.End (group A)
local notation "X₀" => Tors A p a K
local notation "U" => AddMonoid.End X₀
local notation "E" => param A p a K
local notation "S" => Module.End F (n → F)
local notation "Q" => Fraction.RatRing p U
local notation "ι" => Fraction.lift p U
local notation "c" => embed p a e
local notation "J" => joint p a e
local notation "rel" => Compatible.Common (joint p a e) p (AlgHom.toRingHom (Fraction.lift p U))
local notation "λ₀" => coefficient A p a K
local notation "ι₀" => algebraMap F S
open scoped TensorProduct

section Coefficients
omit [DecidableEq n] [Fintype n]

theorem rational (z : ℚ_[p]) :
    rel (algebraMap ℚ_[p] Q z) (ι₀ (algebraMap ℚ_[p] F z)) := by
  obtain ⟨r,b,hb⟩ := Fraction.denominator z
  refine ⟨r,Scalars.action p V b,?_,?_⟩
  · change ι (algebraMap ℤ_[p] U b) = _
    rw [AlgHom.commutes,IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Q,hb,map_mul,map_pow,map_natCast]
  · have ht : ι₀ (algebraMap ℚ_[p] F (algebraMap ℤ_[p] ℚ_[p] b)) =
        (p : S)^r * ι₀ (algebraMap ℚ_[p] F z) := by
      rw [hb,map_mul,map_pow,map_natCast,map_mul,map_pow,map_natCast]
    rw [← ht]
    exact scalar_action p a e b

theorem root : rel (λ₀ ζ) (ι₀ ζ) := by
  have h : ι₀ (ζ-1) + 1 = ι₀ ζ := by rw [map_sub,map_one,sub_add_cancel]
  rw [coefficient_zeta,← h]
  exact Compatible.Common.add (parameter_action p a e) Compatible.Common.one

theorem scalar (z : F) : rel (λ₀ z) (ι₀ z) := by
  obtain ⟨g,rfl⟩ := (Cyclo.basis p a).exists_eq_aeval' z
  rw [Cyclo.generator]
  induction g using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add,map_add,map_add]; exact hg.add hh
  | monomial i z =>
    rw [Polynomial.aeval_monomial,map_mul,map_pow,AlgHom.commutes,map_mul,map_pow]
    exact (rational p a e z).mul ((root p a e).pow _)

end Coefficients

variable (m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n) (hi : m.Integral)
local notation "φ" => Betti.marked A m hi p a
local notation "κ" => evaluate A p a K
local notation "Λ" => Compatible.Common (joint p a (m.int hi)) p (AlgHom.toRingHom (Fraction.lift p U))
local notation "mat" => QADuality.Periods.matrix A m hi

omit [NumberField K] in
theorem marked_tmul (s : F) (f : B) :
    φ (s ⊗ₜ[ℤ] f) = ι₀ s * Matrix.toLinAlgEquiv' ((mat f).map (algebraMap ℤ F)) := by
  change Matrix.toLinAlgEquiv' (ScalarMatrix.extend (mat) F (s ⊗ₜ[ℤ] f)) = _
  rw [ScalarMatrix.extend_tmul,map_smul,Algebra.smul_def]
  ext x i
  rfl

theorem geometric_action (f : B) :
    Λ (ι (geometric A p a K f)) (Matrix.toLinAlgEquiv' ((mat f).map (algebraMap ℤ F))) := by
  apply Compatible.Common.integral (C := joint p a (m.int hi)) (p := p) («ι» := (ι).toRingHom)
    (u := geometric A p a K f)
  have h : Effective A (geometric A p a K f) := Effective.geom f
  refine ⟨h,fun y => ?_⟩
  have hm : ((mat f).map (algebraMap ℤ ℚ_[p])).map (algebraMap ℚ_[p] F) =
      (mat f).map (algebraMap ℤ F) := by
    ext i j
    simp
  have eq := matrix p a (m.int hi) (on_points A f (AlgebraicClosure K))
    ((mat f).map (algebraMap ℤ ℚ_[p])) (Adic.geometric ℓ m hi f) y (h.tate y) (fun _ => rfl)
  rw [hm] at eq
  exact eq

theorem evaluate_action (x : RationalEnd A p a) : Λ (κ x) (φ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add];exact hx.add hy
  | tmul s f =>
    rw [evaluate_tmul,marked_tmul]
    exact (scalar p a (m.int hi) s).mul (geometric_action p a m hi f)

end QADuality.Comparison
#print axioms QADuality.Comparison.rational
#print axioms QADuality.Comparison.scalar
#print axioms QADuality.Comparison.marked_tmul
#print axioms QADuality.Comparison.geometric_action
#print axioms QADuality.Comparison.evaluate_action
