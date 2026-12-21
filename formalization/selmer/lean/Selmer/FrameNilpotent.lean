import Selmer.CycloRamification

/-!
# Nilpotence of the rotation difference on primary torsion

The binomial argument takes place in the endomorphism ring of an
additive group. Only the natural number coefficients must be central.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic

variable {J k A : Type*} [CommRing J] [StarRing J] [Field k] [AddCommGroup A]
  {p : ℕ} (C : Cyclo.Data J k p) (hp : Irreducible p) (r : AddMonoid.End A)
  (cyc : r ^ p = 1)

include C hp cyc in
theorem rotation_dvd : (p : AddMonoid.End A) ∣ (r-1)^p := by
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, p = a+1 := ⟨p-1,by have h := hp.ne_zero; omega⟩
  have sum : (r-1+1)^(a+1) = 1 := by rw [sub_add_cancel,cyc]
  rw [(Commute.one_right _).add_pow, Finset.sum_range_succ, Finset.sum_range_succ'] at sum
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one,pow_zero,Nat.choose_zero_right] at sum
  have mid : (↑(a+1 : ℕ) : AddMonoid.End A) ∣
      ∑ i ∈ Finset.range a, (r-1)^(i+1) * ↑((a+1).choose (i+1)) := by
    apply Finset.dvd_sum
    intro i hi
    rw [(Nat.cast_commute _ _).symm.eq]
    exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast
      (C.choose_dvd hp (Nat.succ_pos i) (Nat.succ_lt_succ (Finset.mem_range.mp hi)))) _
  obtain ⟨t,ht⟩ := mid
  refine ⟨-t,?_⟩
  rw [mul_neg,← ht]
  rw [add_right_comm] at sum
  exact eq_neg_of_add_eq_zero_right (add_right_cancel (sum.trans (zero_add _).symm))

include C hp cyc in
theorem rotation_factor (n : ℕ) :
    ∃ a : AddMonoid.End A, (r-1)^(p*n) = (p : AddMonoid.End A)^n * a := by
  obtain ⟨a,ha⟩ := rotation_dvd C hp r cyc
  refine ⟨a^n,?_⟩
  rw [pow_mul,ha,(Nat.cast_commute p a).mul_pow]

include C hp cyc in
theorem rotation_kills (n : ℕ) (x : A) (h : p^n • x = 0) :
    ((r-1)^(p*n)) x = 0 := by
  obtain ⟨a,ha⟩ := rotation_factor C hp r cyc n
  rw [ha,← Nat.cast_pow,(Nat.cast_commute (p^n) a).eq]
  change a ((↑(p^n : ℕ) : AddMonoid.End A) x) = 0
  rw [AddMonoid.End.natCast_apply,h,map_zero]

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.rotation_dvd
#print axioms Selmer.SwitchRing.Frame.Arithmetic.rotation_factor
#print axioms Selmer.SwitchRing.Frame.Arithmetic.rotation_kills
