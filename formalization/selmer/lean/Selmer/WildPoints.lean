import Selmer.WildOrdinary
import Selmer.GeoControl
import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Data.Nat.Choose.Sum

/-!
# Detecting a rational point by a local lattice

A finite-index subgroup of positive rank separated for the p-adic
filtration suffices. The subgroup need not be preserved by ζ. Only
ζᵖ = 1 is used, through the binomial identity modulo p.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Wild
open Filter

variable {Y : Type*} [AddCommGroup Y] {p : ℕ}

/-- A local lattice is used only for separation and positive rank.
In particular an open copy of a nonzero finite power of ℤₚ suffices. -/
def LatticeAt (p : ℕ) (Y : Type*) [AddCommGroup Y] : Prop :=
  ∃ U : AddSubgroup Y, Finite (Y ⧸ U) ∧ (∃ x : U, x ≠ 0) ∧
    ∀ x : U, (∀ n : ℕ, ∃ y : U, (p ^ n) • y = x) → x = 0

theorem LatticeAt.not_divisible (lat : LatticeAt p Y) :
    ¬ Function.Surjective (fun x : Y => p • x) := by
  obtain ⟨U,fin,⟨x,hx⟩,sep⟩ := lat
  intro sur
  let q := QuotientAddGroup.mk' U
  letI : Finite (Y ⧸ U) := fin
  have onto : Function.Surjective (fun y : Y ⧸ U => p • y) := by
    intro y
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective U y
    obtain ⟨b,rfl⟩ := sur a
    exact ⟨q b,(map_nsmul q p b).symm⟩
  have inj := Finite.injective_iff_surjective.mpr onto
  have inner : Function.Surjective (fun y : U => p • y) := by
    intro y
    obtain ⟨a,ha⟩ := sur y.val
    have mem : a ∈ U := by
      apply (QuotientAddGroup.eq_zero_iff a).mp
      apply inj
      change p • q a = p • (0 : Y ⧸ U)
      rw [← map_nsmul,show p • a = y.val from ha,smul_zero]
      exact (QuotientAddGroup.eq_zero_iff y.val).mpr y.property
    exact ⟨⟨a,mem⟩,Subtype.ext ha⟩
  apply hx
  apply sep
  intro n
  induction n with
  | zero => exact ⟨x,by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨y,rfl⟩ := ih
    obtain ⟨z,hz⟩ := inner y
    exact ⟨z,by rw [pow_succ,mul_smul,show p • z = y from hz]⟩

private theorem divides_choose (hp : Irreducible p) {i : ℕ} (hi : i ≠ 0)
    (hlt : i < p) : p ∣ p.choose i := by
  have cop : p.Coprime i := by
    obtain ⟨d,hd⟩ := Nat.gcd_dvd_left p i
    rcases hp.isUnit_or_isUnit hd with h | h
    · exact Nat.isUnit_iff.mp h
    · rw [Nat.isUnit_iff.mp h,mul_one] at hd
      exact (Nat.not_le_of_lt hlt (Nat.le_of_dvd (Nat.pos_of_ne_zero hi)
        (hd.symm ▸ Nat.gcd_dvd_right p i))).elim
  apply cop.dvd_of_dvd_mul_right
  cases p with
  | zero => exact (hp.ne_zero rfl).elim
  | succ n =>
    cases i with
    | zero => exact (hi rfl).elim
    | succ i => exact ⟨n.choose i,(Nat.succ_mul_choose_eq n i).symm⟩

/-- For ζ = 1 + φ of order dividing p, φᵖ has image in pY.
Evaluation in Y/pY avoids assuming a ring action on the point group. -/
theorem cyclotomic_power (hp : Irreducible p) (φ : AddMonoid.End Y)
    (cyc : (φ + 1) ^ p = 1) (x : Y) : ∃ y : Y, p • y = (φ ^ p) x := by
  let U := (p : AddMonoid.End Y).range
  let q := QuotientAddGroup.mk' U
  let ev : AddMonoid.End Y →+ Y ⧸ U :=
    { toFun := fun t => q (t x)
      map_zero' := map_zero q
      map_add' := fun t u => map_add q (t x) (u x) }
  have zero (t : AddMonoid.End Y) : p • ev t = 0 := by
    change p • q (t x) = 0
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨t x,rfl⟩
  have mid (i : ℕ) (hi : i ∈ Finset.range p) (hn : i ≠ 0) :
      ev (φ ^ i * 1 ^ (p-i) * (p.choose i : AddMonoid.End Y)) = 0 := by
    obtain ⟨a,ha⟩ := divides_choose hp hn (Finset.mem_range.mp hi)
    rw [ha,← Nat.cast_comm,← nsmul_eq_mul,map_nsmul,mul_smul,smul_comm,zero,smul_zero]
  have eq := congrArg ev cyc
  rw [(Commute.one_right φ).add_pow,Finset.sum_range_succ,map_add,map_sum,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hp.ne_zero)) mid] at eq
  have he : ev (φ ^ p) = 0 := by
    simpa using eq
  exact (QuotientAddGroup.eq_zero_iff _).mp he

theorem LatticeAt.not_surjective (lat : LatticeAt p Y) (hp : Irreducible p)
    (φ : AddMonoid.End Y) (cyc : (φ + 1) ^ p = 1) : ¬ Function.Surjective φ := by
  intro h
  have onto (n : ℕ) : Function.Surjective (φ ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact fun x => ⟨x,rfl⟩
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp h
  apply lat.not_divisible
  intro x
  obtain ⟨y,rfl⟩ := onto p x
  exact cyclotomic_power hp φ cyc y

variable {G R D A : Type*} [Group G] [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup A] {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
  {N : G → Filter G} {π : R} {E : Embedding J M}

namespace Division
variable (F : Division π N E)

def rationalMap : AddMonoid.End (rational M) where
  toFun x := ⟨F.φ x.val,fun g => by rw [← F.commute,x.property g]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- No index formula for the rational isogeny is needed. -/
theorem point (hp : Irreducible p) (lat : LatticeAt p (rational M))
    (cyc : (F.φ + 1) ^ p = 1) : Point F := by
  have compat (x : rational M) (n : ℕ) :
      (((F.rationalMap + 1) ^ n) x).val = ((F.φ + 1) ^ n) x.val := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change F.φ (((F.rationalMap + 1) ^ n) x).val + (((F.rationalMap + 1) ^ n) x).val = _
      rw [ih]
      rfl
  have eq : (F.rationalMap + 1) ^ p = 1 :=
    AddMonoidHom.ext fun x => Subtype.ext ((compat x p).trans (by rw [cyc]; rfl))
  by_contra h
  apply lat.not_surjective hp F.rationalMap eq
  intro x
  by_contra hx
  exact h ⟨x.val,x.property,fun ⟨z,hz,e⟩ => hx ⟨⟨z,hz⟩,Subtype.ext e⟩⟩

end Division
end Selmer.KummerPreimage.Wild

#print axioms Selmer.KummerPreimage.Wild.LatticeAt.not_divisible
#print axioms Selmer.KummerPreimage.Wild.cyclotomic_power
#print axioms Selmer.KummerPreimage.Wild.LatticeAt.not_surjective
#print axioms Selmer.KummerPreimage.Wild.Division.point
