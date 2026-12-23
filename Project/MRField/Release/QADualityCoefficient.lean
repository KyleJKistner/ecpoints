import MRField.Release.QADualityCyclotomic
import MRField.Release.QADualityProjection
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# From the endomorphism algebra over the ramified field to the two lattices

The coefficient-field generator goes to 1 + the trace parameter. We
prove compatibility with the global cyclotomic order and with
multiplication in the tensor product, including for noncommuting
geometric endomorphisms.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
namespace QADuality
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open MRField MRScout MRScout.Abelian MRScout.Lattice
open scoped Classical TensorProduct

attribute [local instance] Arithmetic.rationalCyclotomic

namespace Cyclo
open Polynomial
variable {p a : ℕ} [hp : Fact p.Prime] {B : Type} [Ring B] [Algebra ℚ_[p] B]

def integral (p a : ℕ) [hp : Fact p.Prime] : Coeff.O p a →ₐ[ℤ] L p a :=
  (Coeff.primitive p a).integralPowerBasisOfPrimePow.lift (zeta p a) (by
    rw [Coeff.basis_gen,Coeff.minimal]
    simpa [aeval_def,eval₂_eq_eval_map,IsRoot.def] using
      (primitive p a).isRoot_cyclotomic (pow_pos hp.out.pos _))

theorem integral_z : integral p a (Coeff.z p a) = zeta p a := by
  unfold integral
  rw [← Coeff.basis_gen,PowerBasis.lift_gen]

theorem integral_pi : integral p a (Coeff.pi p a) = zeta p a - 1 := by
  rw [Coeff.pi,map_sub,integral_z,map_one]

variable (y : B) (hy : ∑ i ∈ Finset.range p, (y^(p^a))^i = 0)

def act : L p a →ₐ[ℚ_[p]] B :=
  (basis p a).lift y (by
    rw [minimal,cyclotomic_prime_pow_eq_geom_sum hp.out,map_sum]
    simpa only [map_pow,aeval_X] using hy)

theorem act_zeta : act y hy (zeta p a) = y := by
  rw [← generator,act,PowerBasis.lift_gen]

theorem act_mem (S : Subalgebra ℚ_[p] B) (h : y ∈ S) (x : L p a) : act y hy x ∈ S := by
  obtain ⟨f,rfl⟩ := (basis p a).exists_eq_aeval' x
  rw [act,PowerBasis.lift_aeval]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add];exact S.add_mem hf hg
  | monomial i c =>
    rw [aeval_monomial]
    exact S.mul_mem (S.algebraMap_mem c) (S.pow_mem h i)

theorem act_commute {u : B} (h : Commute y u) (x : L p a) : Commute (act y hy x) u := by
  obtain ⟨f,rfl⟩ := (basis p a).exists_eq_aeval' x
  rw [act,PowerBasis.lift_aeval]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add];exact hf.add_left hg
  | monomial i c =>
    rw [aeval_monomial]
    exact (show Commute (algebraMap ℚ_[p] B c) u from Algebra.commutes c u).mul_left (h.pow_left i)
end Cyclo

variable {k K : Type} [Field k] [Field K] [Algebra k K] (A : SAV.AbVar k)
    {p a : ℕ} [hp : Fact p.Prime]
local notation "E" => param A p a K
local notation "R" => AddMonoid.End (Tors A p a K)
local notation "Q" => Fraction.RatRing p R
local notation "ι" => Fraction.lift p R

theorem relation : ∑ i ∈ Finset.range p, ((ι E+1)^(p^a))^i = 0 := by
  have h : poly p a E = 0 := Primary.restrict_poly p poly_trace
  simpa only [poly,map_sum,map_pow,map_add,map_one,map_zero] using congrArg ι h

def coefficient (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :
    Cyclo.L p a →ₐ[ℚ_[p]] Fraction.RatRing p (AddMonoid.End (Tors A p a K)) :=
  Cyclo.act _ (relation A)

theorem coefficient_zeta : coefficient A p a K (Cyclo.zeta p a) = ι E + 1 :=
  Cyclo.act_zeta _ _

theorem coefficient_parameter : coefficient A p a K (Cyclo.zeta p a - 1) = ι E := by
  rw [map_sub,coefficient_zeta,map_one,add_sub_cancel_right]

theorem coefficient_mem (u : Cyclo.L p a) : coefficient A p a K u ∈ generated A p a K :=
  Cyclo.act_mem _ _ _ (Subalgebra.add_mem _ (param_mem A) (Subalgebra.one_mem _)) u

theorem coefficient_commute (u : Cyclo.L p a) (f : CategoryTheory.End (group A)) :
    Commute (coefficient A p a K u) (ι (geometric A p a K f)) :=
  Cyclo.act_commute _ _ (((Effective.geom f).comm.symm.map ι).add_left (Commute.one_left _)) u

theorem coefficient_order (u : Coeff.O p a) :
    coefficient A p a K (Cyclo.integral p a u) = ι (order A p a K u) := by
  let f := (coefficient A p a K).toRingHom.toIntAlgHom.comp (Cyclo.integral p a)
  let g := (ι).toRingHom.toIntAlgHom.comp (order A p a K)
  have h : f = g := by
    apply (Coeff.primitive p a).integralPowerBasisOfPrimePow.algHom_ext
    rw [Coeff.basis_gen]
    change coefficient A p a K (Cyclo.integral p a (Coeff.z p a)) = ι (order A p a K (Coeff.z p a))
    have e : order A p a K (Coeff.z p a) = E+1 := Coeff.realizes_z _ _
    rw [Cyclo.integral_z,coefficient_zeta,e,map_add,map_one]
  exact DFunLike.congr_fun h u

abbrev RationalEnd (p a : ℕ) [Fact p.Prime] :=
  Cyclo.L p a ⊗[ℤ] CategoryTheory.End (group A)

def geometricRat (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :
    CategoryTheory.End (group A) →ₐ[ℤ] Fraction.RatRing p (AddMonoid.End (Tors A p a K)) where
  toRingHom := (Fraction.lift p _).toRingHom.comp (geometric A p a K)
  commutes' z := by
    let F := (Fraction.lift p _).toRingHom.comp (geometric A p a K)
    exact DFunLike.congr_fun
      (Subsingleton.elim (F.comp (algebraMap ℤ (CategoryTheory.End (group A))))
        (algebraMap ℤ (Fraction.RatRing p (AddMonoid.End (Tors A p a K))))) z

def evaluate (p a : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra k K] :
    RationalEnd A p a →ₐ[ℚ_[p]] Fraction.RatRing p (AddMonoid.End (Tors A p a K)) :=
  Algebra.TensorProduct.lift (coefficient A p a K)
    (geometricRat A p a K)
      (coefficient_commute A)

theorem evaluate_tmul (c : Cyclo.L p a) (f : CategoryTheory.End (group A)) :
    evaluate A p a K (c ⊗ₜ[ℤ] f) = coefficient A p a K c * ι (geometric A p a K f) := rfl

theorem evaluate_mem (x : RationalEnd A p a) : evaluate A p a K x ∈ generated A p a K := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add]; exact Subalgebra.add_mem _ hu hv
  | tmul c f =>
    rw [evaluate_tmul]
    exact Subalgebra.mul_mem _ (coefficient_mem A _) (geom_mem A _)

variable [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ]
    {L : (group A).alg.X.Line} {T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L}
    (j : AlgebraicClosure K →ₐ[K] ℂ)

def of_end (hT : T.Positive) {x : RationalEnd A p a} (id : IsIdempotentElem x) :
    Projection A T j (evaluate A p a K x) :=
  Projection.of_mem hT (evaluate_mem A x) (by unfold IsIdempotentElem;rw [← map_mul,id.eq])

end QADuality
#print axioms QADuality.Cyclo.act
#print axioms QADuality.coefficient_parameter
#print axioms QADuality.coefficient_order
#print axioms QADuality.evaluate_tmul
#print axioms QADuality.evaluate_mem
#print axioms QADuality.of_end
