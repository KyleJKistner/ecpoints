import Selmer.DivisibleCharacterPrimary
import OAI.NumberTheory.ShaAV.Selmer.Limit

/-!
# Identifying the two targets of the Pontryagin dual

The arithmetic basic class of p^(-n) goes to the class of 1/p^n
in the p-primary subgroup of ℚ/ℤ. The scalar action on characters
is contragredient on both sides.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Global.Characters
open Selmer.Duality SAV.Selmer Function

variable (p : ℕ) [h : Fact p.Prime]

def fraction (n : ℕ) : Pruefer p :=
  ⟨RatModInt.proj (1 / ((p ^ n : ℕ) : ℚ)), n,
    by simpa only [Int.cast_one] using RatModInt.killed (pow_pos h.out.pos n) 1⟩

theorem fraction_killed (n : ℕ) : p ^ n • fraction p n = 0 := by
  apply Subtype.ext
  exact (show (p ^ n) • (fraction p n).val = 0 from by
    simpa only [fraction,Int.cast_one] using RatModInt.killed (pow_pos h.out.pos n) 1)

theorem fraction_reduces (i j : ℕ) (hij : i ≤ j) :
    p ^ (j-i) • fraction p j = fraction p i := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hij
  apply Subtype.ext
  change p ^ (i+r-i) • RatModInt.proj _ = RatModInt.proj _
  have hne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.out.ne_zero
  rw [Nat.add_sub_cancel_left,← map_nsmul,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_pow,pow_add,one_div,mul_inv_rev,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hne),one_mul,one_div]

theorem fraction_zsmul (n : ℕ) (a : ℤ) :
    (a • fraction p n).val = RatModInt.proj (a / ((p ^ n : ℕ) : ℚ)) := by
  change a • RatModInt.proj _ = _
  rw [← map_zsmul,zsmul_eq_mul,← mul_div_assoc,mul_one]

theorem fraction_zero (n : ℕ) (a : ℤ) :
    a • fraction p n = 0 ↔ (p : ℤ)^n ∣ a := by
  rw [← Subtype.val_inj,fraction_zsmul]
  change RatModInt.proj _ = 0 ↔ _
  rw [RatModInt.fraction_zero_iff (pow_pos h.out.pos n),Nat.cast_pow]

theorem generate (x : Pruefer p) : ∃ (n : ℕ) (a : ℤ), a • fraction p n = x := by
  obtain ⟨n,hn⟩ := x.property
  obtain ⟨q,hq⟩ := RatModInt.surj x.val
  rw [← hq,← map_nsmul,nsmul_eq_mul,RatModInt.proj_zero_iff] at hn
  obtain ⟨a,ha⟩ := hn
  refine ⟨n,a,Subtype.ext ?_⟩
  rw [fraction_zsmul,ha,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr
    (pow_pos h.out.pos n).ne'),hq]

def comparison : QpZp p →+ Pruefer p :=
  (exists_basic_hom (fraction p) (fraction_killed p) (fraction_reduces p)).choose

theorem comparison_basic (n : ℕ) : comparison p (basic p n) = fraction p n :=
  (exists_basic_hom (fraction p) (fraction_killed p) (fraction_reduces p)).choose_spec n

theorem comparison_bijective : Bijective (comparison p) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro d
    obtain ⟨n,a,rfl⟩ := basic_gen d
    rw [map_zsmul,comparison_basic,fraction_zero,zsmul_basic_zero]
    exact id
  · intro x
    obtain ⟨n,a,rfl⟩ := generate p x
    exact ⟨a • basic p n,by rw [map_zsmul,comparison_basic]⟩

def prueferEquiv : QpZp p ≃+ Pruefer p :=
  AddEquiv.ofBijective _ (comparison_bijective p)

section Dual
variable (R A : Type*) [CommRing R] [StarRing R] [AddCommGroup A] [Module R A]

/-- The cyclotomic action is given by conjugation on the input of a character. -/
@[instance_reducible] def contragredient : Module R (A →+ QpZp p) :=
  inferInstanceAs (Module R (StarDual A (QpZp p)))

theorem contragredient_apply (r : R) (f : A →+ QpZp p) (a : A) :
    letI := contragredient p R A
    (r • f) a = f (star r • a) := rfl

def dualEquiv :
    letI := contragredient p R A
    StarDual A (Pruefer p) ≃ₗ[R] (A →+ QpZp p) :=
  letI := contragredient p R A
  { toFun := fun f => (prueferEquiv p).symm.toAddMonoidHom.comp (show A →+ Pruefer p from f)
    invFun := fun f => (prueferEquiv p).toAddMonoidHom.comp f
    left_inv := fun f => DFunLike.ext _ _ fun a => (prueferEquiv p).apply_symm_apply (f a)
    right_inv := fun f => DFunLike.ext _ _ fun a => (prueferEquiv p).symm_apply_apply (f a)
    map_add' := fun f g => DFunLike.ext _ _ fun a => map_add (prueferEquiv p).symm (f a) (g a)
    map_smul' := fun _ _ => rfl }

end Dual

end ECPoints.Global.Characters

#print axioms ECPoints.Global.Characters.comparison_bijective
#print axioms ECPoints.Global.Characters.dualEquiv
