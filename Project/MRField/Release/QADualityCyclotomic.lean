import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Taylor

/-!
# The ramified coefficient field

The translated prime-power cyclotomic polynomial is Eisenstein in
ℤₚ. Thus the full cyclotomic relation on a rational operator, with
no additional minimal-polynomial hypothesis, defines the action of L.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace QADuality.Cyclo
open Polynomial IsCyclotomicExtension
variable (p a : ℕ) [hp : Fact p.Prime]
local notation "q" => p^(a+1)
local notation "P" => Polynomial.comp (cyclotomic q ℤ_[p]) (X+1)
local notation "I" => Ideal.span {(p : ℤ_[p])}

theorem monic : (P).Monic := by
  rw [show (X + 1 : ℤ_[p][X]) = X + C 1 by simp]
  exact (cyclotomic.monic _ _).comp (monic_X_add_C 1) (by rw [natDegree_X_add_C];exact one_ne_zero)

theorem prime : (I).IsPrime :=
  (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.out.ne_zero)).mpr PadicInt.prime_p

theorem eisenstein : (P).IsEisensteinAt I := by
  apply (monic p a).isEisensteinAt_of_mem_of_notMem (prime p).ne_top
  · have h := (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p a).isWeaklyEisensteinAt.map
      (Int.castRingHom ℤ_[p])
    rw [map_comp,map_cyclotomic,Polynomial.map_add,map_X,Polynomial.map_one,
      Ideal.submodule_span_eq,Ideal.map_span,Set.image_singleton,map_natCast] at h
    exact fun {_} hi => h.mem hi
  · have e : (P).coeff 0 = (p : ℤ_[p]) := by
      rw [coeff_zero_eq_eval_zero,eval_comp,cyclotomic_prime_pow_eq_geom_sum hp.out,
        eval_add,eval_X,eval_one,zero_add,eval_finsetSum]
      simp only [eval_pow,eval_X,one_pow,Finset.sum_const,Finset.card_range,Nat.smul_one_eq_cast]
    rw [e,Ideal.span_singleton_pow,Ideal.mem_span_singleton,sq]
    rintro ⟨b,hb⟩
    apply (PadicInt.prime_p (p := p)).not_dvd_one
    exact ⟨b,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)
      (by rw [mul_one,← mul_assoc]; exact hb)⟩

theorem translated : Irreducible P := by
  apply (eisenstein p a).irreducible (prime p) (monic p a).isPrimitive
  rw [natDegree_comp,natDegree_cyclotomic,show (X+1 : ℤ_[p][X]) = X + C 1 by simp,
    natDegree_X_add_C,mul_one]
  exact Nat.totient_pos.mpr (pow_pos hp.out.pos _)

theorem irreducible : Irreducible (cyclotomic q ℚ_[p]) := by
  have h := ((monic p a).irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).mp
    (translated p a)
  rw [map_comp,map_cyclotomic,Polynomial.map_add,map_X,Polynomial.map_one] at h
  apply (MulEquiv.irreducible_iff (taylorEquiv (1 : ℚ_[p]))).mp
  change Irreducible (taylor (1 : ℚ_[p]) (cyclotomic q ℚ_[p]))
  rwa [taylor_apply,C_1]

abbrev L (p a : ℕ) [Fact p.Prime] := CyclotomicField (p^(a+1)) ℚ_[p]

def zeta := IsCyclotomicExtension.zeta q ℚ_[p] (L p a)

theorem primitive : IsPrimitiveRoot (zeta p a) q := zeta_spec _ _ _

def basis := (primitive p a).powerBasis ℚ_[p]

theorem generator : (basis p a).gen = zeta p a := (primitive p a).powerBasis_gen _

theorem minimal : minpoly ℚ_[p] (basis p a).gen = cyclotomic q ℚ_[p] := by
  rw [generator]
  exact ((primitive p a).minpoly_eq_cyclotomic_of_irreducible (irreducible p a)).symm

theorem rank : Module.finrank ℚ_[p] (L p a) = p^a * (p-1) := by
  rw [(basis p a).finrank,← (basis p a).natDegree_minpoly,minimal,natDegree_cyclotomic,
    Nat.totient_prime_pow_succ hp.out]

end QADuality.Cyclo
#print axioms QADuality.Cyclo.eisenstein
#print axioms QADuality.Cyclo.irreducible
#print axioms QADuality.Cyclo.minimal
#print axioms QADuality.Cyclo.rank
