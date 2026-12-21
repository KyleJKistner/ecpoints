import Selmer.CycloDigits
import Selmer.Difference
import Mathlib.Algebra.Group.Nat.Units

/-!
# Characteristic and distinctness of cyclotomic powers

The residue characteristic follows by taking the linear term of uᵖ = 1
and cancelling a single uniformizer in J. Already at precision two the
p powers are distinct. At precision one all of them coincide.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Cyclo

/-- A vanishing prime in a field is its exact characteristic. -/
theorem cast_zero_iff {p : ℕ} {k : Type*} [Field k]
    (hp : Irreducible p) (hc : (p : k) = 0) (n : ℕ) :
    (n : k) = 0 ↔ p ∣ n := by
  classical
  have ex : ∃ d : ℕ, 0 < d ∧ (d : k) = 0 := ⟨p,Nat.pos_of_ne_zero hp.ne_zero,hc⟩
  let d := Nat.find ex
  have hd : 0 < d ∧ (d : k) = 0 := Nat.find_spec ex
  have minimal (m : ℕ) (h : (m : k) = 0) : d ∣ m := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    by_contra ne
    have e := congrArg (Nat.cast : ℕ → k) (Nat.mod_add_div m d)
    rw [Nat.cast_add,Nat.cast_mul,hd.2,zero_mul,add_zero,h] at e
    exact Nat.find_min ex (Nat.mod_lt m hd.1) ⟨Nat.pos_of_ne_zero ne,e⟩
  have eq : p = d := by
    obtain ⟨a,ha⟩ := minimal p hc
    rcases hp.isUnit_or_isUnit ha with u | u
    · exact (one_ne_zero (show (1 : k) = 0 by
        simpa only [Nat.isUnit_iff.mp u,Nat.cast_one] using hd.2)).elim
    · rwa [Nat.isUnit_iff.mp u,mul_one] at ha
  constructor
  · exact fun h => eq.symm ▸ minimal n h
  · rintro ⟨m,rfl⟩
    rw [Nat.cast_mul,hc,zero_mul]

theorem cast_injective {p : ℕ} {k : Type*} [Field k]
    (hp : Irreducible p) (hc : (p : k) = 0) :
    Function.Injective (fun i : Fin p => (i.val : k)) := by
  have aux (x y : Fin p) (le : y.val ≤ x.val) (h : (x.val : k) = y.val) : x = y := by
    have div := (cast_zero_iff hp hc (x.val - y.val)).mp (by
      rw [Nat.cast_sub le,h,sub_self])
    apply Fin.ext
    by_contra ne
    have bound := Nat.le_of_dvd (show 0 < x.val - y.val by omega) div
    omega
  intro x y h
  rcases le_total y.val x.val with le | le
  · exact aux x y le h
  · exact (aux y x le h.symm).symm

namespace Data
variable {J k : Type*} [CommRing J] [StarRing J] [Field k] {p : ℕ} (A : Data J k p)

/-- The same expansion used in the alternating difference argument. -/
theorem expansion (n : ℕ) : Difference.LinearAtOne A.π (A.u ^ n) (n : J) := by
  have e : Difference.LinearAtOne A.π A.u 1 :=
    ⟨0,by rw [π,mul_zero,add_zero,mul_one,add_sub_cancel]⟩
  simpa only [mul_one] using e.pow n

include A in
/-- No characteristic assumption on the residue was used. -/
theorem char : (p : k) = 0 := by
  obtain ⟨x,hx⟩ := A.expansion p
  rw [A.root] at hx
  have e : A.π * ((p : J) + A.π * x) = 0 := by
    exact add_left_cancel (hx.symm.trans (add_zero _).symm)
  have h : (p : J) + A.π * x = 0 := A.uniformizer.regular (e.trans (mul_zero A.π).symm)
  have r := congrArg A.ρ h
  rwa [map_add,map_natCast,map_mul,A.pi_zero,zero_mul,add_zero,map_zero] at r

variable (hp : Irreducible p)

include A hp in
theorem prime [Finite k] (size : Nat.card k = p) :
    Function.Surjective (Int.cast : ℤ → k) := by
  have bound : Nat.card k ≤ Nat.card (Fin p) := by
    rw [size,Nat.card_eq_fintype_card,Fintype.card_fin]
  intro a
  obtain ⟨i,hi⟩ := ((cast_injective hp A.char).bijective_of_nat_card_le bound).2 a
  exact ⟨i.val,by rw [Int.cast_natCast]; exact hi⟩

include hp in
theorem prime_star [Finite k] (size : Nat.card k = p) {m : ℕ} (hm : 0 < m) (x : A.R m) :
    A.residue hm (star x) = A.residue hm x :=
  A.residue_star (A.prime hp size) hm x

theorem slope {m : ℕ} (hm : 2 ≤ m) {i j : ℕ}
    (e : A.fJ m A.u ^ i = A.fJ m A.u ^ j) : (i : k) = (j : k) := by
  obtain ⟨x,hx⟩ := A.expansion i
  obtain ⟨y,hy⟩ := A.expansion j
  rw [← map_pow,← map_pow,A.eq,hx,hy,add_sub_add_left_eq_sub,← mul_sub] at e
  obtain ⟨t,ht⟩ := dvd_trans (pow_dvd_pow A.π hm) e
  rw [pow_two,mul_assoc] at ht
  have h : (i : J) + A.π * x - ((j : J) + A.π * y) = A.π * t := A.uniformizer.regular ht
  have r := congrArg A.ρ h
  simpa only [map_sub,map_add,map_natCast,map_mul,A.pi_zero,zero_mul,add_zero,sub_eq_zero] using r

include hp in
/-- Distinct character values can first be distinguished at precision two. -/
theorem distinct {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (fun i : Fin p => A.fJ m A.u ^ i.val) :=
  fun _ _ e => cast_injective hp A.char (A.slope hm e)

include hp in
theorem exact_order {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    A.fJ m A.u ^ n = 1 ↔ p ∣ n := by
  constructor
  · intro h
    apply (cast_zero_iff hp A.char n).mp
    simpa only [Nat.cast_zero] using A.slope hm (i := n) (j := 0) (by rw [h,pow_zero])
  · rintro ⟨d,rfl⟩
    rw [pow_mul,A.reduced_root,one_pow]

theorem collapsed (m : ℕ) (hm : m ≤ 1) : A.fJ m A.u = 1 := by
  rw [← map_one (A.fJ m),A.eq]
  simpa only [pow_one] using pow_dvd_pow A.π hm

end Data
end Selmer.Cyclo

#print axioms Selmer.Cyclo.cast_zero_iff
#print axioms Selmer.Cyclo.Data.char
#print axioms Selmer.Cyclo.Data.prime
#print axioms Selmer.Cyclo.Data.prime_star
#print axioms Selmer.Cyclo.Data.slope
#print axioms Selmer.Cyclo.Data.distinct
#print axioms Selmer.Cyclo.Data.exact_order
#print axioms Selmer.Cyclo.Data.collapsed
