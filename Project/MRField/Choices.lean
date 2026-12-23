import MRField.Spectrum
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

/-!
# Number of local choices away from n
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Place Idele
variable {K : Type} [Field K] [NumberField K] {n m : ℕ} (v : FinPlace K)

def residueOrd (n : ℕ) : v.place.Completionˣ →* Multiplicative (ZMod n) where
  toFun x := Multiplicative.ofAdd ((v.ord x : ℤ) : ZMod n)
  map_one' := by simp
  map_mul' := by simp

theorem residueOrd_surj (n : ℕ) : Function.Surjective (residueOrd v n) := by
  intro z
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective z.toAdd
  obtain ⟨b,hb⟩ := v.ord_surjective a
  exact ⟨b,congrArg Multiplicative.ofAdd ((congrArg (Int.cast (R := ZMod n)) hb).trans ha)⟩

theorem ker_residueOrd (n : ℕ) :
    (residueOrd v n).ker = powers v.place.Completionˣ n ⊔ v.place.subgroup := by
  ext x
  change ((v.ord x : ℤ) : ZMod n) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨y,hy⟩ := v.ord_surjective a
    apply Subgroup.mem_sup.mpr
    refine ⟨y ^ n,⟨y,rfl⟩, x / (y ^ n),?_,mul_div_cancel _ _⟩
    rw [← mem_subgroup_ord,v.ord_div,v.ord_pow,hy,ha,sub_self]
  · intro h
    obtain ⟨_,⟨y,rfl⟩,z,hz,rfl⟩ := Subgroup.mem_sup.mp h
    change (n : ℤ) ∣ v.ord (y ^ n * z)
    rw [v.ord_mul,v.ord_pow,mem_subgroup_ord.mpr hz,add_zero]
    exact dvd_mul_right _ _

theorem valuation_index (hn : n ≠ 0) :
    (powers v.place.Completionˣ n ⊔ v.place.subgroup).index = n := by
  have : NeZero n := ⟨hn⟩
  rw [← ker_residueOrd,Subgroup.index_ker, MonoidHom.range_eq_top.mpr (residueOrd_surj v n)]
  simp [Nat.card_eq_fintype_card,ZMod.card]

theorem count_choices (hn : n ≠ 0) (ht : ¬ v.resPrime.val ∣ n) :
    choices n v.place = Nat.card (rootsOfUnity n v.place.Completion) := by
  have q := Subgroup.relIndex_mul_index (show powers v.place.Completionˣ n ≤
    powers v.place.Completionˣ n ⊔ v.place.subgroup from le_sup_left)
  rw [Subgroup.relIndex_sup_left,valuation_index v hn] at q
  have h := v.index_pow_range hn
  rw [padicValNat.eq_zero_of_not_dvd ht,pow_zero,one_pow,mul_one,mul_comm] at h
  exact mul_right_cancel₀ hn (q.trans h)

theorem choices_bounds (hn : n ≠ 0) (ht : ¬ v.resPrime.val ∣ n) :
    0 < choices n v.place ∧ choices n v.place ≤ n := by
  have : NeZero n := ⟨hn⟩
  rw [count_choices v hn ht]
  exact ⟨Nat.card_pos,card_rootsOfUnity _ _⟩

theorem choices_mono (hn : n ≠ 0) (hd : m ∣ n) :
    choices m v.place ≤ choices n v.place := by
  let U := powers v.place.Completionˣ n
  have : U.FiniteIndex := v.finiteIndex_pow_range hn
  apply Subgroup.index_antitone
  apply Subgroup.comap_mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨t,rfl⟩ := hd
  exact ⟨x ^ t,(pow_mul' x m t).symm⟩

end Ray
end MRField
#print axioms MRField.Ray.count_choices
