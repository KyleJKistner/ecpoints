import Bridge.DiscBound
import Mathlib.Data.Nat.Squarefree

/-!
# The shape of a cyclic prime-degree conductor
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Discriminant

theorem prime_shape {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (sf : Squarefree m)
    (away : p ∉ m.primeFactors) (hn : n ≤ 2) : Shape p (p^n*m) := by
  apply shape_of_tame hp.pos
  · intro q _ different
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne',
      Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      hp.factorization, Finsupp.single_eq_of_ne different,mul_zero,zero_add]
    exact (Nat.squarefree_iff_factorization_le_one hm.ne').mp sf q
  · have z : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
      rw [Nat.support_factorization]; exact away)
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne', Finsupp.add_apply,z,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,mul_one,add_zero]
    exact hn

end ECPoints.Discriminant
#print axioms ECPoints.Discriminant.prime_shape
