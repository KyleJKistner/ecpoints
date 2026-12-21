import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic.Linarith

/-!
# The discriminant ceiling for cyclotomic subfields

For a field of degree d inside the f-th cyclotomic field, the relative
different gives an inequality at every prime q. The totient correction
is enough to bound the discriminant by f^(d−1) whenever the excess
exponent of q in f times q−1 is strictly less than d.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Discriminant
open NumberField Module

variable {f D d m q : ℕ}

def Shape (d f : ℕ) : Prop :=
  ∀ q ∈ f.primeFactors, (f.factorization q - 1) * (q - 1) < d

theorem ceiling {a b r : ℕ} (hd : 0 < d) (hm : 0 < m)
    (bound : m * b + r ≤ (d * m) * a)
    (loss : r * (q - 1) = d * m)
    (small : (a-1) * (q-1) < d) :
    b ≤ (d - 1) * a := by
  have hs : m * (a-1) < r := by
    by_contra! h
    have he := Nat.mul_le_mul_right (q-1) h
    rw [loss,mul_assoc] at he
    exact (Nat.mul_lt_mul_of_pos_left small hm).not_ge (by simpa [mul_comm d m] using he)
  by_cases ha : a = 0
  · subst a
    simp at bound
    omega
  have h₁ : m * a = m * (a-1) + m := by
    rw [← mul_add_one]
    congr 1
    omega
  have h₂ : (d*m)*a = m*((d-1)*a) + m*a := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    ring
  by_contra! h
  have hu := Nat.mul_le_mul_left m h
  rw [Nat.mul_succ] at hu
  omega

theorem shape_of_tame (hd : 0 < d)
    (tame : ∀ q ∈ f.primeFactors, q ≠ d → f.factorization q ≤ 1)
    (wild : f.factorization d ≤ 2) : Shape d f := by
  intro q hq
  by_cases h : q = d
  · subst q
    exact (Nat.mul_le_mul_right _ (show f.factorization d - 1 ≤ 1 by omega)).trans_lt
      (by simpa using Nat.sub_lt hd (by decide : (0:ℕ) < 1))
  · rwa [Nat.sub_eq_zero_of_le (tame q hq h), zero_mul]

theorem nat_bound (hf : 0 < f) (hD : D ≠ 0) (hd : 0 < d) (hm : 0 < m)
    (tower : d * m = f.totient)
    (dvd : D^m ∣ f^f.totient / ∏ q ∈ f.primeFactors, q ^ (f.totient / (q-1)))
    (shape : Shape d f) : D ∣ f^(d-1) := by
  let N := ∏ q ∈ f.primeFactors, q ^ (f.totient / (q-1))
  have full : D^m * N ∣ f^f.totient := by
    exact (Nat.mul_dvd_mul_right dvd N).trans
      (dvd_of_eq (Nat.div_mul_cancel (Nat.prod_primeFactors_pow_totient_ediv_dvd hf)))
  have all := dvd_trans (dvd_mul_right (D^m) N) full
  apply (Nat.factorization_le_iff_dvd hD (pow_ne_zero _ hf.ne')).mp
  intro q
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : q ∈ f.primeFactors
  · have prime := Nat.prime_of_mem_primeFactors h
    have dv : (q-1) ∣ f.totient := by
      rw [← Nat.totient_prime prime]
      exact Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h)
    have corr : D^m * q^(f.totient / (q-1)) ∣ f^f.totient := by
      refine dvd_trans (Nat.mul_dvd_mul_left _ ?_) full
      exact Finset.dvd_prod_of_mem (fun t => t ^ (f.totient / (t-1))) h
    have hle := (Nat.factorization_le_iff_dvd (mul_ne_zero (pow_ne_zero _ hD)
      (pow_ne_zero _ prime.ne_zero)) (pow_ne_zero _ hf.ne')).mpr corr q
    simp only [Nat.factorization_mul (pow_ne_zero m hD) (pow_ne_zero _ prime.ne_zero),
      Nat.factorization_pow,Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul,
      prime.factorization_self,mul_one] at hle
    apply ceiling (r := f.totient / (q-1)) hd hm _ _ (shape q h)
    · rwa [tower]
    · rw [tower,Nat.div_mul_cancel dv]
  · have z : f.factorization q = 0 := by
      exact Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact h)
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero m hD)
      (pow_ne_zero _ hf.ne')).mpr all q
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,z,mul_zero] at hle
    rw [z,mul_zero]
    exact Nat.le_of_mul_le_mul_left (by rw [mul_zero]; exact hle) hm

theorem cyclotomic_dvd {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [NeZero f] [IsCyclotomicExtension {f} ℚ L]
    (size : Shape (finrank ℚ K) f) :
    (discr K).natAbs ∣ f^(finrank ℚ K - 1) := by
  let : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun x => by
    simp
  have hdeg : finrank ℚ K * finrank K L = f.totient := by
    rw [finrank_mul_finrank,IsCyclotomicExtension.Rat.finrank f L]
  apply nat_bound (NeZero.pos f) (Int.natAbs_ne_zero.mpr (discr_ne_zero K))
    finrank_pos finrank_pos hdeg _ size
  rw [← IsCyclotomicExtension.Rat.natAbs_discr f L,
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)]
  exact dvd_mul_left _ _

end ECPoints.Discriminant

#print axioms ECPoints.Discriminant.nat_bound
#print axioms ECPoints.Discriminant.cyclotomic_dvd
