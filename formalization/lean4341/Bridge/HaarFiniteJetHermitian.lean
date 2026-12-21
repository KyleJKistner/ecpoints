import Bridge.HaarFiniteJetColumn
import Mathlib.Algebra.Star.BigOperators

/-!
# The prescribed column value is a Hermitian commutator target

Every old monomial changes by a sign for each variable. A complete
column minus its newest position has degree j minus one, matching the
transpose sign of the prescribed residue target.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxErrors 8
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8100

namespace ECPoints.Conductor.HaarFinite

open Selmer Selmer.Difference ReadRing Matrix
open scoped Classical

local instance prefixHermitianStar (p : Nat.Primes) (j l : ℕ) :
    StarRing (PrefixRing p j l) := ReadRing.signedStar (ZMod p.val) (Fin j × Fin l) (j - 1)

variable {p : Nat.Primes} {d j l : ℕ} (P : Finset (Fin j × Fin l)) (q : Fin j × Fin l)
local notation "C₀" => PrefixRing p j l
local notation "κ" => ZMod p.val

theorem oldProduct_star (p : Nat.Primes) :
    star (oldProduct p q) = (-1 : PrefixRing p j l) ^ (j - 1) * oldProduct p q := by
  unfold oldProduct
  rw [star_prod]
  have hs (i : Fin j × Fin l) : star (variableAt (ZMod p.val) (Fin j × Fin l) (j - 1) i) =
      -variableAt (ZMod p.val) (Fin j × Fin l) (j - 1) i := ReadRing.star_variable _ _ _ _
  simp only [hs]
  rw [Finset.prod_neg (s := oldColumn q) (variableAt (ZMod p.val) (Fin j × Fin l) (j - 1)),
    oldColumn_card]

private theorem parity_cancel {C : Type} [CommRing C] (j : ℕ) (hj : 0 < j) (x y : C) :
    (-1 : C) ^ (j + 1) * x * ((-1) ^ (j - 1) * y) = y * x := by
  rw [mul_mul_mul_comm, ← pow_add, show j + 1 + (j - 1) = 2 * j by omega,
    pow_mul, neg_one_sq, one_pow, one_mul, mul_comm]

theorem jetTarget_hermitian (hq : q ∉ P) {V : ResidualMatrix p d} (hV : Shape j V) :
    (jetTarget P q V)ᴴ = jetTarget P q V := by
  rw [jetTarget_eq P q hq]
  split
  · ext a b
    rw [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, star_mul, oldProduct_star]
    have hs (x : κ) : star (algebraMap (κ) (C₀) x) = algebraMap (κ) (C₀) x :=
      ReadRing.star_base _ _ _ _
    rw [hs, hV a b, map_mul, map_pow, map_neg, map_one]
    exact parity_cancel j (Nat.zero_lt_of_lt q.1.isLt) _ _
  · exact Matrix.conjTranspose_zero

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.oldProduct_star
#print axioms ECPoints.Conductor.HaarFinite.jetTarget_hermitian
