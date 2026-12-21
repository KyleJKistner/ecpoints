import Selmer.CycloArithmetic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Cyclotomic ramification and exact precision

Expanding (1+π)ᵖ gives π^(p−1) = −p (1+πc). The last factor has
nonzero residue. This proves the ramification identity and obtains the
p-power kernels used by the finite scalar and Weil pairing comparisons.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Cyclo.Data

variable {J k : Type*} [CommRing J] [StarRing J] [Field k] {p : ℕ}
  (A : Data J k p) (hp : Irreducible p)

include A hp in
theorem choose_dvd {i : ℕ} (hi : 0 < i) (hlt : i < p) : p ∣ p.choose i := by
  have h : (i : k) ≠ 0 := fun h =>
    Nat.not_le_of_lt hlt (Nat.le_of_dvd hi ((cast_zero_iff hp A.char i).mp h))
  apply (cast_zero_iff hp A.char _).mp
  have e : p * (p-1).choose (i-1) = p.choose i * i := by
    simpa only [Nat.succ_pred_eq_of_pos hi,Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hp.ne_zero)]
      using Nat.succ_mul_choose_eq p.pred i.pred
  have z := congrArg (Nat.cast : ℕ → k) e
  rw [Nat.cast_mul,Nat.cast_mul,A.char,zero_mul] at z
  exact (mul_eq_zero.mp z.symm).resolve_right h

section Expansion
variable {a : ℕ} (D : Data J k (a+2)) (ha : Irreducible (a+2))

include ha in
private theorem middle :
    ∃ c : J, (∑ i ∈ Finset.range a, D.π ^ (i+2) * (((a+2).choose (i+2) : ℕ) : J)) =
      D.π ^ 2 * ((↑(a+2) : J) * c) := by
  refine ⟨∑ i ∈ Finset.range a, D.π ^ i * (↑((a+2).choose (i+2) / (a+2)) : J),?_⟩
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have div := D.choose_dvd ha (i := i+2) (by omega) (Nat.add_lt_add_right (Finset.mem_range.mp hi) 2)
  have eq := congrArg (Nat.cast : ℕ → J) (Nat.mul_div_cancel' div)
  rw [Nat.cast_mul] at eq
  rw [pow_add,← eq]
  ring

include ha in
private theorem expansion_unit : ∃ c : J, D.π ^ (a+1) = (↑(a+2) : J) * -(1 + D.π * c) := by
  obtain ⟨c,hc⟩ := middle D ha
  have root : (D.π + 1) ^ (a+2) = 1 := by rw [π,sub_add_cancel,D.root]
  rw [add_pow,Finset.sum_range_succ,Finset.sum_range_succ',Finset.sum_range_succ'] at root
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one,pow_zero,Nat.choose_zero_right,
    Nat.zero_add,Nat.choose_one_right,pow_one] at root
  rw [hc] at root
  refine ⟨c,D.uniformizer.regular ?_⟩
  change D.π * D.π ^ (a+1) = D.π * ((↑(a+2) : J) * -(1 + D.π * c))
  rw [← pow_succ']
  apply sub_eq_zero.mp
  calc
    _ = D.π ^ 2 * ((↑(a+2) : J) * c) + D.π * (↑(a+2) : J) + 1 + D.π ^ (a+2) - 1 := by ring
    _ = 0 := sub_eq_zero.mpr root

end Expansion

include hp in
theorem ramification : Associated (A.π ^ (p - 1)) (p : J) := by
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, p = a+2 := by
    have hn := hp.ne_zero
    have h1 : p ≠ 1 := fun h => hp.not_isUnit (Nat.isUnit_iff.mpr h)
    exact ⟨p-2,by omega⟩
  obtain ⟨c,hc⟩ := expansion_unit A hp
  rw [show a+2-1 = a+1 by omega,hc]
  apply associated_mul_unit_left
  apply A.unit
  rw [map_neg,map_add,map_one,map_mul,A.pi_zero,zero_mul,add_zero]
  exact neg_ne_zero.mpr one_ne_zero

include hp in
theorem ramification_power (n : ℕ) : Associated (A.π ^ ((p-1)*n)) ((p : J) ^ n) := by
  rw [pow_mul]
  exact (A.ramification hp).pow_pow

include hp in
theorem ker_p (n : ℕ) (x : J) :
    A.fJ ((p-1)*n) x = 0 ↔ (p : J) ^ n ∣ x := by
  rw [A.ker,(A.ramification_power hp n).dvd_iff_dvd_left]

include hp in
theorem p_power_zero_iff (m n : ℕ) : (p : A.R m) ^ n = 0 ↔ m ≤ (p-1)*n := by
  rw [← map_natCast (A.fJ m),← map_pow,A.ker,
    ← (A.ramification_power hp n).dvd_iff_dvd_right,A.power_dvd]

end Selmer.Cyclo.Data

#print axioms Selmer.Cyclo.Data.choose_dvd
#print axioms Selmer.Cyclo.Data.ramification
#print axioms Selmer.Cyclo.Data.ramification_power
#print axioms Selmer.Cyclo.Data.ker_p
#print axioms Selmer.Cyclo.Data.p_power_zero_iff
