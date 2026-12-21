import Mathlib.Algebra.MvPolynomial.Eval
import Bridge.HaarFiniteExpansion

/-!
# The square-zero polynomial ring used to test mixed terms

Over the residue field take one variable per selected position. Impose
the squares and the products on more than j distinct variables. This lets
the arithmetic argument supply a single matrix identity in this quotient.
The lift below then supplies every test required for coefficient uniqueness.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.ReadRing

open MvPolynomial
open scoped Classical

variable (K Q : Type) [CommRing K] (j : ℕ)

/-- The relations of the square-free polynomial algebra truncated in degree j. -/
def relations : Set (MvPolynomial Q K) :=
  Set.range (fun q : Q => (X q : MvPolynomial Q K) ^ 2) ∪
    {a | ∃ T : Finset Q, j < T.card ∧ a = ∏ q ∈ T, X q}

abbrev Poly := MvPolynomial Q K ⧸ Ideal.span (relations K Q j)

def base : K →+* Poly K Q j := (Ideal.Quotient.mk _).comp C

def variableAt (q : Q) : Poly K Q j := Ideal.Quotient.mk _ (X q)

theorem square (q : Q) : variableAt K Q j q * variableAt K Q j q = 0 := by
  rw [← pow_two, variableAt, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inl ⟨q, rfl⟩)

theorem high (T : Finset Q) (ht : j < T.card) :
    (∏ q ∈ T, variableAt K Q j q) = 0 := by
  unfold variableAt
  rw [← map_prod, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inr ⟨T, ht, rfl⟩)

section Lift
variable {K Q j} {S : Type} [CommRing S]
    (f : K →+* S) (x : Q → S) (hx : ∀ q, x q * x q = 0)
    (ht : ∀ T : Finset Q, j < T.card → (∏ q ∈ T, x q) = 0)

include hx ht in
theorem relations_le :
    Ideal.span (relations K Q j) ≤ RingHom.ker (eval₂Hom f x) := by
  apply Ideal.span_le.mpr
  rintro a (⟨q, rfl⟩ | ⟨T, hT, rfl⟩)
  · rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, eval₂Hom_X', pow_two, hx]
  · simp only [SetLike.mem_coe, RingHom.mem_ker, map_prod, eval₂Hom_X']
    exact ht T hT

def lift : Poly K Q j →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom f x) (fun _ h => RingHom.mem_ker.mp (relations_le f x hx ht h))

@[simp] theorem lift_base (a : K) :
    lift f x hx ht (base K Q j a) = f a := by
  exact eval₂Hom_C f x a

@[simp] theorem lift_variable (q : Q) :
    lift f x hx ht (variableAt K Q j q) = x q := by
  exact eval₂Hom_X' f x q

end Lift

section Coefficients
variable {K Q j} [Fintype Q]

def polynomial (j : ℕ) (a : Finset Q → K) : Poly K Q j :=
  ∑ T, base K Q j (a T) * ∏ q ∈ T, variableAt K Q j q

theorem polynomial_eq_iff (a b : Finset Q → K) :
    polynomial j a = polynomial j b ↔ ∀ T : Finset Q, T.card ≤ j → a T = b T := by
  constructor
  · intro h T hT
    apply Selmer.Difference.truncated_unique j a b _ T hT
    intro S _ f x hx ht
    have h' := congrArg (lift f x hx ht) h
    simpa only [polynomial, map_sum, map_mul, map_prod, lift_base, lift_variable] using h'
  · intro h
    refine Finset.sum_congr rfl fun T _ => ?_
    rcases le_or_gt T.card j with ht | ht
    · rw [h T ht]
    · rw [high K Q j T ht, mul_zero, mul_zero]

end Coefficients
end ECPoints.Conductor.HaarFinite.ReadRing

#print axioms ECPoints.Conductor.HaarFinite.ReadRing.square
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.high
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.lift_base
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.lift_variable

#print axioms ECPoints.Conductor.HaarFinite.ReadRing.polynomial_eq_iff
