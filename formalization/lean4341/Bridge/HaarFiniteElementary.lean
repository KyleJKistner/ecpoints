import Bridge.HaarFiniteResidual

/-!
# Elementary residue matrices suffice

In each degree, use one signed pair for every strictly upper triangular
position. In odd degrees also use the diagonal matrix units. These matrices
generate the whole allowed shape group additively over the prime field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open scoped Classical

variable {p : Nat.Primes} {k d m j l : ℕ}

/-- The off-diagonal shape dictated by the parity of the order. -/
def pairShape (p : Nat.Primes) (j : ℕ) (i r : Fin d) : ResidualMatrix p d :=
  Matrix.single i r 1 + (-1 : ZMod p.val) ^ (j + 1) • Matrix.single r i 1

private theorem sign_sq (p : Nat.Primes) (j : ℕ) :
    (-1 : ZMod p.val) ^ (j + 1) * (-1 : ZMod p.val) ^ (j + 1) = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow (show Even (j + 1 + (j + 1)) from ⟨j + 1, rfl⟩)

theorem pairShape_swap (p : Nat.Primes) (j : ℕ) (i r : Fin d) :
    pairShape p j i r = (-1 : ZMod p.val) ^ (j + 1) • pairShape p j r i := by
  rw [pairShape, pairShape, smul_add, smul_smul, sign_sq, one_smul, add_comm]

theorem pairShape_shape (p : Nat.Primes) (j : ℕ) (i r : Fin d) :
    Shape j (pairShape p j i r) := by
  have ht : (pairShape p j i r).transpose =
      (-1 : ZMod p.val) ^ (j + 1) • pairShape p j i r := by
    rw [← pairShape_swap]
    simp only [pairShape, Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_smul]
  exact fun u v => congrFun (congrFun ht u) v

theorem diagonal_shape (p : Nat.Primes) (hj : Odd j) (i : Fin d) :
    Shape j (Matrix.single i i 1 : ResidualMatrix p d) := by
  intro u v
  simp only [hj.add_one.neg_one_pow, one_mul, Matrix.single_apply, and_comm]

/-- An additive subgroup of matrices over the prime field is closed under
its scalar action. -/
theorem subgroup_smul (H : AddSubgroup (ResidualMatrix p d)) {A : ResidualMatrix p d}
    (h : A ∈ H) (c : ZMod p.val) : c • A ∈ H := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective c
  rw [Int.cast_smul_eq_zsmul]
  exact H.zsmul_mem h z

/-- Sum over all ordered positions. Each off-diagonal entry is counted twice. -/
theorem Shape.sum_pairShape {A : ResidualMatrix p d} (h : Shape j A) :
    (∑ i, ∑ r, (A i r) • pairShape p j i r) = (2 : ZMod p.val) • A := by
  let s := (-1 : ZMod p.val) ^ (j + 1)
  have he : (∑ i, ∑ r, A i r • Matrix.single i r (1 : ZMod p.val)) = A := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single A).symm
  have ht : (∑ i, ∑ r, A i r • s • Matrix.single r i (1 : ZMod p.val)) = s • A.transpose := by
    calc
      _ = s • (∑ i, ∑ r, A i r • Matrix.single i r (1 : ZMod p.val)).transpose := by
        simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_single,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
      _ = _ := by rw [he]
  have hs : s • A.transpose = A := by
    ext i r
    change s * A r i = A i r
    rw [h i r, ← mul_assoc, show s * (-1 : ZMod p.val) ^ (j + 1) = 1 from sign_sq p j, one_mul]
  simp only [pairShape, smul_add, Finset.sum_add_distrib]
  rw [he, ht, hs, two_smul]

/-- Elementary targets generate every admissible shape. No off-diagonal
targets are needed in dimension one. -/
theorem Shape.mem_of_elementary (hp : 3 ≤ p.val) {A : ResidualMatrix p d}
    (ha : Shape j A) (H : AddSubgroup (ResidualMatrix p d))
    (hpairs : ∀ i r : Fin d, i < r → pairShape p j i r ∈ H)
    (hdiag : Odd j → ∀ i : Fin d, Matrix.single i i 1 ∈ H) :
    A ∈ H := by
  have hpair (i r : Fin d) : pairShape p j i r ∈ H := by
    rcases lt_trichotomy i r with hl | he | hg
    · exact hpairs i r hl
    · subst r
      rcases Nat.even_or_odd j with hj | hj
      · simpa only [pairShape, pow_succ, hj.neg_one_pow, one_mul, neg_one_smul,
          add_neg_cancel] using H.zero_mem
      · exact H.add_mem (hdiag hj i) (subgroup_smul H (hdiag hj i) _)
    · rw [pairShape_swap]
      exact subgroup_smul H (hpairs r i hg) _
  have ht : (2 : ZMod p.val) • A ∈ H := by
    rw [← ha.sum_pairShape]
    exact H.sum_mem fun i _ => H.sum_mem fun r _ => subgroup_smul H (hpair i r) _
  have : Fact p.val.Prime := ⟨p.property⟩
  have hh := subgroup_smul H ht (2 : ZMod p.val)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ (two_ne_zero_of_odd hp), one_smul] at hh

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.pairShape_shape
#print axioms ECPoints.Conductor.HaarFinite.diagonal_shape
#print axioms ECPoints.Conductor.HaarFinite.Shape.sum_pairShape
#print axioms ECPoints.Conductor.HaarFinite.Shape.mem_of_elementary
