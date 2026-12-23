import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Integral cyclotomic coefficients

The entire group of geometric points need only carry the action of
the global order. At its unique prime over p we have the exact
ramification relation, hence the two filtrations are cofinal.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Coeff
open NumberField IsCyclotomicExtension Polynomial Ideal
variable (p a : ℕ) [hp : Fact p.Prime]

abbrev K (p a : ℕ) := CyclotomicField (p^(a+1)) ℚ
abbrev O (p a : ℕ) := 𝓞 (K p a)
abbrev e (p a : ℕ) := p^a * (p-1)

theorem e_pos : 0 < e p a := Nat.mul_pos (pow_pos hp.out.pos _)
  (Nat.sub_pos_of_lt hp.out.one_lt)

local instance rat_cyc (d : ℕ) :
    IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) := by
  apply Eq.mpr (congrArg (fun S : Algebra ℚ (CyclotomicField d ℚ) =>
    @IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) _ _ S)
    (Subsingleton.elim (inferInstance : Algebra ℚ (CyclotomicField d ℚ)) (CyclotomicField.algebra d ℚ)))
  infer_instance

theorem primitive : IsPrimitiveRoot (zeta (p^(a+1)) ℚ (K p a)) (p^(a+1)) :=
  zeta_spec _ _ _

def z : O p a := (primitive p a).toInteger
def pi : O p a := z p a - 1

theorem ramified : Associated (pi p a ^ e p a) (p : O p a) := by
  have h := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p a (primitive p a)
  rw [map_span,Set.image_singleton,map_natCast,span_singleton_pow,
    IsCyclotomicExtension.Rat.finrank (p^(a+1)) (K p a),Nat.totient_prime_pow_succ hp.out] at h
  exact span_singleton_eq_span_singleton.mp h.symm

theorem basis_gen : (primitive p a).integralPowerBasisOfPrimePow.gen = z p a :=
  (primitive p a).integralPowerBasisOfPrimePow_gen

theorem minimal : minpoly ℤ (z p a) = cyclotomic (p^(a+1)) ℤ := by
  rw [← RingOfIntegers.minpoly_coe]
  exact (cyclotomic_eq_minpoly (primitive p a) (pow_pos hp.out.pos _)).symm

variable {p a} {R : Type} [Ring R] (T : R)

def realizes (h : ∑ i ∈ Finset.range p, (T ^ (p^a)) ^ i = 0) : O p a →ₐ[ℤ] R :=
  (primitive p a).integralPowerBasisOfPrimePow.lift T (by
    rw [basis_gen,minimal,cyclotomic_prime_pow_eq_geom_sum hp.out,map_sum]
    simpa only [map_pow,aeval_X])

@[simp] theorem realizes_z (h : ∑ i ∈ Finset.range p, (T ^ (p^a)) ^ i = 0) :
    realizes T h (z p a) = T := by
  rw [← basis_gen]
  simp only [realizes,PowerBasis.lift_gen]

@[simp] theorem realizes_pi (h : ∑ i ∈ Finset.range p, (T ^ (p^a)) ^ i = 0) :
    realizes T h (pi p a) = T - 1 := by
  rw [pi,map_sub,realizes_z,map_one]

theorem commutes (h : ∑ i ∈ Finset.range p, (T ^ (p^a)) ^ i = 0)
    {X : R} (hx : Commute X T) (u : O p a) : Commute X (realizes T h u) := by
  obtain ⟨q,rfl⟩ := (primitive p a).integralPowerBasisOfPrimePow.exists_eq_aeval' u
  rw [basis_gen]
  induction q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add]; exact hf.add_right hg
  | monomial i c =>
    rw [aeval_monomial,map_mul,map_pow,AlgHom.commutes,realizes_z]
    exact (show Commute X _ from (Algebra.commutes c X).symm).mul_right (hx.pow_right i)

theorem factors (h : ∑ i ∈ Finset.range p, (T ^ (p^a)) ^ i = 0) :
    ∃ u : Rˣ, (T - 1) ^ e p a * u.val = (p : R) ∧
        Commute T u.val ∧ Commute T (u⁻¹).val := by
  let f := realizes T h
  obtain ⟨u,hu⟩ := ramified p a
  refine ⟨Units.map f.toRingHom.toMonoidHom u,?_,?_,?_⟩
  · change _ * f u.val = _
    rw [← show f (pi p a) = T - 1 from realizes_pi T h,← map_pow,← map_mul,hu,map_natCast]
  · exact (show f (z p a) = T from realizes_z T h) ▸
      (Commute.all (z p a) u.val).map f
  · exact (show f (z p a) = T from realizes_z T h) ▸
      (Commute.all (z p a) (u⁻¹).val).map f

end MRField.Coeff
#print axioms MRField.Coeff.factors
