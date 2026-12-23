import MRField.Release.QADualityDagger

/-!
# Adjoint elements in the endomorphism algebra over L

The alternating integral period form gives both adjoint identities.
A positive integer multiple of each geometric adjoint is algebraized
over the ground field. The extension here fixes all of L.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 6400
namespace QADuality
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open MRField Orbit MRScout MRScout.Abelian MRScout.Lattice
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] [Algebra K ℂ]
    [IsScalarTower k K ℂ] (A : SAV.AbVar k)
    {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => SAV.GK K
local notation "V" => Change.fibre A p a K
local notation "X" => Tors A p a K
local notation "E" => param A p a K
local notation "R" => AddMonoid.End X
local notation "Q" => Fraction.RatRing p R
local notation "ι" => Fraction.lift p R
local notation "F" => Cyclo.L p a
local notation "λ₀" => coefficient A p a K
local notation "κ" => evaluate A p a K
local notation "B" => CategoryTheory.End (group A)


omit [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem PeriodAdjoint.flip (hT : T.Positive) (f g : B) (h : PeriodAdjoint A T hT f g) :
    PeriodAdjoint A T hT g f := by
  intro v w
  have e := congrArg Neg.neg (h w v)
  have alt := (T.riemann (abVar A) hT).intForm_alt
  rw [LinearMap.IsAlt.neg alt,LinearMap.IsAlt.neg alt] at e
  exact e.symm

namespace Dagger
variable {A T j}
    {u v : AddMonoid.End (Tors A p a K)}
    {x y z w : Fraction.RatRing p (AddMonoid.End (Tors A p a K))}

local notation "ζ" => Cyclo.zeta p a

theorem rational (s : ℚ_[p]) :
    Dagger A T j (algebraMap ℚ_[p] Q s) (algebraMap ℚ_[p] Q s) := by
  obtain ⟨m,b,hb⟩ := Fraction.denominator s
  have e : ι (Scalars.action p V b) = (p^m : ℕ) • algebraMap ℚ_[p] Q s := by
    change ι (algebraMap ℤ_[p] R b) = _
    rw [AlgHom.commutes,IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Q,hb,map_mul,map_pow,
      map_natCast,nsmul_eq_mul,Nat.cast_pow]
  exact ⟨p^m,pow_pos hp.out.pos m,_,_,Arithmetic.padic b,Arithmetic.padic b,e,e⟩

theorem scalar (s : F) : Dagger A T j (λ₀ s) (λ₀ s) := by
  obtain ⟨f,rfl⟩ := (Cyclo.basis p a).exists_eq_aeval' s
  rw [Cyclo.generator]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add];exact hf.add hg
  | monomial i b =>
    rw [Polynomial.aeval_monomial,map_mul,map_pow,AlgHom.commutes,coefficient_zeta]
    have h : Dagger A T j (ι E+1) (ι E+1) := parameter.add one
    have t := (rational (A := A) (T := T) (j := j) (a := a) b).mul (h.pow i)
    rwa [← (Algebra.commutes b ((ι E+1)^i))] at t

open scoped TensorProduct

theorem tensor (hT : T.Positive) (s : F) (f : B) :
    ∃ y : RationalEnd A p a, Dagger A T j (κ (s ⊗ₜ[ℤ] f)) (κ y) := by
  obtain ⟨m,hm,g,h⟩ := Rosati.exists_adjoint A T hT f
  let t := s / (m : F)
  have e : t * m = s := div_mul_cancel₀ s (Nat.cast_ne_zero.mpr hm.ne')
  refine ⟨t ⊗ₜ[ℤ] g,?_⟩
  rw [evaluate_tmul,evaluate_tmul,(coefficient_commute A t g).eq]
  have hg : Dagger A T j (ι (geometric A p a K (m • f))) (ι (geometric A p a K g)) :=
    integral (Arithmetic.of_period hT _ _ h) (Arithmetic.of_period hT _ _ (h.flip A T hT (m • f) g))
  have ht := (scalar (A := A) (T := T) (j := j) t).mul hg
  rwa [map_nsmul,map_nsmul,nsmul_eq_mul,← mul_assoc,← map_natCast λ₀,← map_mul,e] at ht

theorem exists_on (hT : T.Positive) (x : RationalEnd A p a) :
    ∃ y : RationalEnd A p a, Dagger A T j (κ x) (κ y) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨u+v,?_⟩
    rw [map_add,map_add]
    exact hu.add hv
  | tmul s f => exact tensor hT s f

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem commute (x : RationalEnd A p a) : Commute (ι E) (κ x) := by
  rw [← coefficient_parameter]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add];exact hx.add_right hy
  | tmul s f =>
    rw [evaluate_tmul]
    exact ((Commute.all _ _).map λ₀).mul_right (coefficient_commute A _ _)

theorem opposite_scaled (hT : T.Positive) {x y : RationalEnd A p a}
    (h : Dagger A T j (κ x) (κ y)) (P : Projection A T j (κ x)) :
    ι P.second.e = (ι E)^P.l * κ y := by
  apply realizes hT _ P.arithmetic
  rw [P.scaled,((commute y).pow_left P.l).eq]
  exact (parameter.pow P.l).mul h

end Dagger
end QADuality
#print axioms QADuality.PeriodAdjoint.flip
#print axioms QADuality.Dagger.scalar
#print axioms QADuality.Dagger.exists_on
#print axioms QADuality.Dagger.opposite_scaled
