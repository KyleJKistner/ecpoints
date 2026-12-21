import Selmer.DivisibleCharacter
import Mathlib.Algebra.Field.Rat

/-!
# The rational circle as a character target

Its elements killed by n are represented by 0/n through (n-1)/n.
The class of 1/n gives a nonzero value for an element of order n > 1.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Duality

/-- The additive group of rational numbers modulo integers. -/
abbrev RatModInt := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

namespace RatModInt

def proj : ℚ →+ RatModInt := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))

theorem surj : Function.Surjective proj := QuotientAddGroup.mk'_surjective _

theorem proj_zero_iff (q : ℚ) : proj q = 0 ↔ ∃ a : ℤ, (a : ℚ) = q := by
  change (q : RatModInt) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff,AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul,mul_one]

theorem divisible : Divisible RatModInt := by
  intro n hn x
  obtain ⟨q,rfl⟩ := surj x
  refine ⟨proj (q / n),?_⟩
  change n • proj (q / n) = proj q
  rw [← map_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem extends_group (A : Type*) [AddCommGroup A] : Extends A RatModInt :=
  divisible.extends_group A

theorem killed {n : ℕ} (hn : 0 < n) (a : ℤ) : n • proj (a / (n : ℚ)) = 0 := by
  rw [← map_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),proj_zero_iff]
  exact ⟨a,rfl⟩

theorem fraction_zero_iff {n : ℕ} (hn : 0 < n) (a : ℤ) :
    proj (a / (n : ℚ)) = 0 ↔ (n : ℤ) ∣ a := by
  rw [proj_zero_iff]
  have nz : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,Rat.intCast_injective ?_⟩
    rw [Int.cast_mul,Int.cast_natCast,mul_comm]
    exact ((eq_div_iff nz).mp hb).symm
  · rintro ⟨b,rfl⟩
    refine ⟨b,(eq_div_iff nz).mpr ?_⟩
    rw [Int.cast_mul,Int.cast_natCast,mul_comm]

theorem unit_fraction {n : ℕ} (hn : 1 < n) :
    proj (1 / (n : ℚ)) ≠ 0 ∧ n • proj (1 / (n : ℚ)) = 0 := by
  have pos : 0 < n := Nat.lt_trans Nat.zero_lt_one hn
  constructor
  · have h : ¬ (n : ℤ) ∣ (1 : ℤ) := by
      simpa only [Int.natCast_one] using
        (mt Int.natCast_dvd_natCast.mp (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hn))
    simpa only [Int.cast_one] using mt (fraction_zero_iff pos 1).mp h
  · simpa only [Int.cast_one] using killed pos 1

private theorem reduce_fraction {n : ℕ} (hn : 0 < n) (a : ℤ) :
    proj (((a % (n : ℤ) : ℤ) : ℚ) / n) = proj (a / (n : ℚ)) := by
  have nz : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Int.emod_def,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_div,
    mul_comm (n : ℚ),mul_div_cancel_right₀ _ nz,map_sub]
  rw [(proj_zero_iff _).mpr ⟨_,rfl⟩,sub_zero]

theorem torsionBound : TorsionBound RatModInt := by
  intro n hn
  let f : Fin n → {x : RatModInt // n • x = 0} :=
    fun i => ⟨_,killed hn (i.val : ℤ)⟩
  have onto : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨q,rfl⟩ := surj x
    rw [← map_nsmul,nsmul_eq_mul,proj_zero_iff] at hx
    obtain ⟨a,ha⟩ := hx
    have pos := Int.natCast_pos.mpr hn
    have nn := Int.emod_nonneg a pos.ne'
    let i : Fin n := ⟨(a % n).toNat,(Int.toNat_lt nn).mpr (Int.emod_lt_of_pos a pos)⟩
    refine ⟨i,Subtype.ext ?_⟩
    change proj (((i.val : ℤ) : ℚ) / n) = proj q
    have hi : (i.val : ℤ) = a % n := Int.toNat_of_nonneg nn
    rw [hi,reduce_fraction hn,ha,mul_comm,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  refine ⟨Finite.of_surjective f onto,?_⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using Nat.card_le_card_of_surjective f onto

theorem exists_detects {S : Type*} [CommRing S] [Finite S]
    {s : S} (ne : s ≠ 0) (soc : ∀ x : S, x ≠ 0 → x ∣ s) :
    ∃ χ : S →+ RatModInt, Detects χ :=
  divisible.exists_detects ne soc (fun _ hn _ => ⟨_,unit_fraction hn⟩)

end RatModInt
end Selmer.Duality

#print axioms Selmer.Duality.RatModInt.extends_group
#print axioms Selmer.Duality.RatModInt.torsionBound
#print axioms Selmer.Duality.RatModInt.exists_detects
