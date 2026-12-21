import Bridge.DiscPrime
import Bridge.DiscShape

/-!
# Lower divisibility for a square-free tame modulus and a wild depth at most two

A single inertia witness at each prime of the proposed modulus suffices.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace ECPoints.Discriminant
open OAI.NumberTheory.RankCircuits.XL North
open NumberField Module
open scoped Classical

variable (F : IntermediateField ℚ QB) [NumberField F] [IsGalois ℚ F]
variable (p : Nat.Primes) {n m : ℕ}

theorem tame_dvd (d : finrank ℚ F = p.val) (hm : 0 < m) (sf : Squarefree m)
    (hit : ∀ q : Nat.Primes, q.val ∈ m.primeFactors → Hits F q) :
    m ^ (p.val - 1) ∣ (discr F).natAbs := by
  have hd : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero _)
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hm.ne') hd).mp
  intro q
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : q ∈ m.primeFactors
  · let r : Nat.Primes := ⟨q,Nat.prime_of_mem_primeFactors h⟩
    have hv := prime_dvd F r (by rw [d];exact p.property) (hit r h) (a := 1) (Or.inl rfl)
    rw [mul_one,d] at hv
    have hm1 := (Nat.squarefree_iff_factorization_le_one hm.ne').mp sf q
    exact (Nat.mul_le_mul_left _ hm1).trans (by
      rw [mul_one]
      exact (r.property.pow_dvd_iff_le_factorization hd).mp hv)
  have h0 : m.factorization q = 0 :=
    Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  rw [h0, mul_zero]
  exact Nat.zero_le _

theorem modulus_dvd (d : finrank ℚ F = p.val) (hm : 0 < m) (sf : Squarefree m)
    (away : p.val ∉ m.primeFactors) (hn : n ≤ 2)
    (tame : ∀ q : Nat.Primes, q.val ∈ m.primeFactors → Hits F q)
    (wild : n ≠ 0 → Hits F p) :
    (p.val^n*m)^(p.val-1) ∣ (discr F).natAbs := by
  have hc : p.val.Coprime m := p.property.coprime_iff_not_dvd.mpr fun h =>
    away (Nat.mem_primeFactors.mpr ⟨p.property,h,hm.ne'⟩)
  rw [mul_pow]
  refine ((hc.pow_left _).pow _ _).mul_dvd_of_dvd_of_dvd ?_ (tame_dvd F p d hm sf tame)
  by_cases hz : n = 0
  · simp [hz]
  have hv := prime_dvd F p (by rw [d]; exact p.property) (wild hz) (a := n)
    (by rw [d]; omega)
  rw [d] at hv
  rwa [← pow_mul, mul_comm]

end ECPoints.Discriminant

#print axioms ECPoints.Discriminant.modulus_dvd
