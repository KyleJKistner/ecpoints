import MRField.Generated
import Mathlib.Data.ZMod.Units

/-!
# Randomizing a generator

Unit powers modulo a common exponent are permutations of the group
and act transitively on the generators of each cyclic subgroup.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.CyclicTests
open Finset Subgroup
open scoped Classical
variable {G : Type} [Group G] [Fintype G]

variable {n : ℕ} [NeZero n]

def rotate (a : (ZMod n)ˣ) (x : G) := x ^ a.val.val

theorem rotate_mul (x : G) (hx : x^n = 1) (a b : (ZMod n)ˣ) :
    rotate b (rotate a x) = rotate (a*b) x := by
  unfold rotate
  rw [← pow_mul]
  apply pow_eq_pow_of_modEq _ hx
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rfl

theorem rotate_one (x : G) (hx : x^n = 1) : rotate (1 : (ZMod n)ˣ) x = x := by
  apply Eq.trans _ (pow_one x)
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by rw [Nat.cast_one,ZMod.natCast_zmod_val]; rfl)) hx

def perm (h : ∀ x : G, x^n = 1) (a : (ZMod n)ˣ) : G ≃ G where
  toFun := rotate a
  invFun := rotate a⁻¹
  left_inv x := by rw [rotate_mul x (h x),mul_inv_cancel,rotate_one x (h x)]
  right_inv x := by rw [rotate_mul x (h x),inv_mul_cancel,rotate_one x (h x)]

theorem transitive (h : ∀ x : G, x^n = 1) (x y : G) (he : zpowers x = zpowers y) :
    ∃ a : (ZMod n)ˣ, rotate a x = y := by
  obtain ⟨i,hi⟩ := mem_powers_iff_mem_zpowers.mpr (he.symm ▸ mem_zpowers y : y ∈ zpowers x)
  obtain ⟨j,hj⟩ := mem_powers_iff_mem_zpowers.mpr (he ▸ mem_zpowers x : x ∈ zpowers y)
  change x^i = y at hi
  change y^j = x at hj
  have hc : (i : ZMod (orderOf x)) * j = 1 := by
    rw [← Nat.cast_mul,← Nat.cast_one (R := ZMod _),ZMod.natCast_eq_natCast_iff,
      ← (isOfFinOrder_of_finite x).pow_eq_pow_iff_modEq,pow_mul,hi,hj,pow_one]
  have hd := orderOf_dvd_of_pow_eq_one (h x)
  let b : (ZMod (orderOf x))ˣ := ⟨i,j,hc,(mul_comm _ _).trans hc⟩
  obtain ⟨a,ha⟩ := (ZMod.unitsMap_surjective hd) b
  refine ⟨a,Eq.trans ?_ hi⟩
  apply (isOfFinOrder_of_finite x).pow_eq_pow_iff_modEq.mpr
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_val,← ZMod.unitsMap_val hd,ha]

def randomize (n : ℕ) [NeZero n] (f : G → ℝ) (x : G) :=
  (∑ a : (ZMod n)ˣ, f (rotate a x)) / (Fintype.card (ZMod n)ˣ : ℝ)

theorem randomize_eq (h : ∀ x : G, x^n = 1) (f : G → ℝ) (x y : G)
    (he : zpowers x = zpowers y) : randomize n f x = randomize n f y := by
  obtain ⟨a,rfl⟩ := transitive h x y he
  unfold randomize
  simp_rw [rotate_mul x (h x)]
  exact congrArg (· / (Fintype.card (ZMod n)ˣ : ℝ))
    (Equiv.sum_comp (Equiv.mulLeft a) (fun b => f (rotate b x))).symm

theorem randomize_sum (h : ∀ x : G, x^n = 1) (f : G → ℝ) :
    ∑ x, randomize n f x = ∑ x, f x := by
  unfold randomize
  simp only [div_eq_mul_inv]
  rw [← sum_mul,sum_comm]
  have he (a : (ZMod n)ˣ) : ∑ x, f (rotate a x) = ∑ x, f x := Equiv.sum_comp (perm h a) f
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  rw [← div_eq_mul_inv]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

theorem randomize_abs (n : ℕ) [NeZero n] (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (x : G) :
    |randomize n f x| ≤ 1 := by
  have h : 0 < (Fintype.card (ZMod n)ˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [randomize,abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 (fun _ _ => hf _)).trans_eq
    (by rw [card_univ,nsmul_eq_mul,mul_one]))

end MRField.CyclicTests
#print axioms MRField.CyclicTests.randomize_eq
