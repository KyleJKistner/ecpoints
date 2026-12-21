import Bridge.HaarFiniteQuotient
import Selmer.CycloDigits

/-!
# Residual shapes of skew-Hermitian matrices

The involution multiplies the j-th leading coefficient by (-1)^j.
Consequently the leading matrix is symmetric in odd degree and alternating
in even degree for odd residue characteristic. Skew projection of a lift
of half the residual matrix realizes every allowed shape.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open Selmer.Cyclo ECPoints.Statement
open scoped Classical

section Shapes

variable {F : Type*} [Field F] {D : Type*} {j : ℕ}

/-- The condition Bᵗ = (-1)^(j+1) B on the residue matrix. -/
def Shape (j : ℕ) (B : Matrix D D F) : Prop :=
  ∀ i k, B k i = (-1 : F) ^ (j + 1) * B i k

/-- Additive group of possible residual matrices in degree j. -/
def shapes (F D : Type*) [Field F] (j : ℕ) : AddSubgroup (Matrix D D F) where
  carrier := {B | Shape j B}
  zero_mem' := by intro i k; simp
  add_mem' := by
    intro A B hA hB i k
    rw [Matrix.add_apply, Matrix.add_apply, hA i k, hB i k, mul_add]
  neg_mem' := by
    intro A hA i k
    rw [Matrix.neg_apply, Matrix.neg_apply, hA i k, mul_neg]

theorem Shape.symmetric {B : Matrix D D F} (h : Shape j B) (hj : Odd j) :
    B.transpose = B := by
  ext i k
  simpa only [Matrix.transpose_apply, pow_succ, hj.neg_one_pow, neg_mul_neg, one_mul] using h i k

theorem Shape.skew {B : Matrix D D F} (h : Shape j B) (hj : Even j) :
    B.transpose = -B := by
  ext i k
  simpa only [Matrix.transpose_apply, Matrix.neg_apply, pow_succ, hj.neg_one_pow, one_mul, neg_one_mul] using h i k

theorem Shape.diagonal {B : Matrix D D F} (h : Shape j B) (hj : Even j)
    (h2 : (2 : F) ≠ 0) (i : D) : B i i = 0 := by
  have e : B i i = -B i i := congrFun (congrFun (h.skew hj) i) i
  apply (mul_eq_zero.mp (show (2 : F) * B i i = 0 from by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact e)).resolve_left h2

private theorem Shape.flip {B : Matrix D D F} (h : Shape j B) (i k : D) :
    (-1 : F) ^ j * B k i = -B i k := by
  rw [h i k, ← mul_assoc, pow_succ, ← mul_assoc, ← pow_add]
  have he : Even (j + j) := ⟨j, rfl⟩
  rw [he.neg_one_pow, one_mul, neg_one_mul]

end Shapes

section Coefficients

variable {J F D : Type*} [CommRing J] [StarRing J] [Field F] {n j m : ℕ} (C : Data J F n)

/-- Exact integral equality underlying the sign on the leading coefficient. -/
theorem star_uniformizer : star C.π = C.π * (-star C.u) := by
  change star (C.u - 1) = (C.u - 1) * (-star C.u)
  rw [star_sub, star_one, mul_neg, sub_mul, C.unitary, one_mul, neg_sub]

/-- Cancelling a common power inside the quotient preserves the residue
whenever the degree is strictly below the precision. -/
theorem coeff_residue_eq (hj : j < m) (x y : C.R m)
    (h : C.fJ m C.π ^ j * x = C.fJ m C.π ^ j * y) :
    C.residue (Nat.zero_lt_of_lt hj) x = C.residue (Nat.zero_lt_of_lt hj) y := by
  obtain ⟨x, rfl⟩ := C.onto m x
  obtain ⟨y, rfl⟩ := C.onto m y
  rw [← map_pow, ← map_mul, ← map_mul, C.eq, ← mul_sub] at h
  obtain ⟨t, ht⟩ := dvd_trans (pow_dvd_pow C.π (show j + 1 ≤ m from hj)) h
  rw [pow_succ, mul_assoc] at ht
  rw [C.residue_apply, C.residue_apply, ← sub_eq_zero, ← map_sub, C.kernel]
  exact ⟨t, C.cancel j ht⟩

theorem coeff_higher_iff (hj : j < m) (x : C.R m) :
    C.fJ m C.π ^ (j + 1) ∣ C.fJ m C.π ^ j * x ↔
      C.residue (Nat.zero_lt_of_lt hj) x = 0 := by
  constructor
  · rintro ⟨y, h⟩
    rw [pow_succ, mul_assoc] at h
    rw [coeff_residue_eq C hj _ _ h, map_mul, C.residue_apply, C.pi_zero, zero_mul]
  · intro h
    obtain ⟨y, hy⟩ := (C.residue_kernel _ x).mp h
    exact ⟨y, by rw [hy, pow_succ, mul_assoc]⟩

/-- The leading shape in a truncated coefficient ring is forced by skew symmetry. -/
theorem shape_of_skew (hprime : Function.Surjective (Int.cast : ℤ → F)) (hj : j < m)
    (B : Matrix D D (C.R m))
    (hs : (C.fJ m C.π ^ j • B).conjTranspose = -(C.fJ m C.π ^ j • B)) :
    Shape j (B.map (C.residue (Nat.zero_lt_of_lt hj))) := by
  intro i k
  have he : star (C.fJ m C.π ^ j * B i k) = -(C.fJ m C.π ^ j * B k i) :=
    congrFun (congrFun hs k) i
  rw [star_mul, star_pow, ← C.starf, star_uniformizer, map_mul, map_neg, C.starf,
    mul_pow] at he
  have he' : C.fJ m C.π ^ j * B k i =
      C.fJ m C.π ^ j * -((-star (C.fJ m C.u)) ^ j * star (B i k)) := by
    rw [mul_neg, ← mul_assoc, mul_comm _ (star (B i k)), he, neg_neg]
  rw [Matrix.map_apply, Matrix.map_apply, coeff_residue_eq C hj _ _ he']
  rw [map_neg, map_mul, map_pow, map_neg, C.residue_star hprime,
    C.residue_apply, C.u_one, C.residue_star hprime, pow_succ]
  ring

/-- Lift a residue matrix of the required parity by skew projection.
Division by two is needed only in the residue field. -/
theorem lift_shape (hprime : Function.Surjective (Int.cast : ℤ → F)) (h2 : (2 : F) ≠ 0)
    (A : Matrix D D F) (ha : Shape j A) :
    ∃ B : Matrix D D J, (C.π ^ j • B).conjTranspose = -(C.π ^ j • B) ∧ B.map C.ρ = A := by
  let L : Matrix D D J := Matrix.of (fun i k => C.lift (A i k / 2))
  let B := L - (-star C.u) ^ j • L.conjTranspose
  refine ⟨B, ?_, ?_⟩
  · have he : C.π ^ j • B = C.π ^ j • L - (C.π ^ j • L).conjTranspose := by
      rw [Matrix.conjTranspose_smul, star_pow, star_uniformizer, mul_pow, mul_smul]
      exact smul_sub _ _ _
    rw [he, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]
  · ext i k
    simp only [B, L, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, smul_eq_mul, map_sub, map_mul, map_pow,
      map_neg, C.rho_star hprime, C.u_one, C.lift_spec]
    rw [← mul_div_assoc, ha.flip i k]
    field_simp
    ring

end Coefficients

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.Shape.diagonal
#print axioms ECPoints.Conductor.HaarFinite.coeff_residue_eq
#print axioms ECPoints.Conductor.HaarFinite.coeff_higher_iff
#print axioms ECPoints.Conductor.HaarFinite.shape_of_skew
#print axioms ECPoints.Conductor.HaarFinite.lift_shape
