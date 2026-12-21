import Bridge.NorthPrufer

/-!
# The character module and its finite quotients

On a p-primary group, precomposition through any coefficient map
from ℤₚ agrees with the usual ℤₚ action by postcomposition. Conjugation
on the coefficients is allowed. No topology on the module is needed.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Global.Characters
open Selmer.Duality SAV.Selmer Function

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

def reduceEquiv (f : A ≃ₗ[R] B) (x : R) : ModScalar A x ≃ₗ[R] ModScalar B x :=
  Submodule.Quotient.equiv _ _ f (by
    ext b
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨f a,(map_smul f x a).symm⟩
    · rintro ⟨b,rfl⟩
      exact ⟨x • f.symm b,⟨_,rfl⟩,by
        change f (x • f.symm b) = x • b
        rw [map_smul,f.apply_symm_apply]⟩)

variable (p : ℕ) [Fact p.Prime] [StarRing R]

def finiteDualEquiv (R A : Type*) [CommRing R] [StarRing R]
    [AddCommGroup A] [Module R A] (x : R) :
    letI := contragredient p R A
    ModScalar (StarDual A (Pruefer p)) x ≃ₗ[R] ModScalar (A →+ QpZp p) x :=
  letI := contragredient p R A
  reduceEquiv (dualEquiv p R A) x

omit [StarRing R] in
theorem extend_integer (ι : ℤ_[p] →+* R) (a : A) {n : ℕ}
    (ha : (p^n) • a = 0) (x : ℤ_[p]) (m : ℤ)
    (hm : PadicInt.toZModPow n x = (m : ZMod (p^n))) :
    ι x • a = m • a := by
  have hd : (p : ℤ_[p])^n ∣ x - m := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
      map_sub,map_intCast,hm,sub_self]
  obtain ⟨b,hb⟩ := hd
  rw [← Int.cast_smul_eq_zsmul R,← sub_eq_zero,← sub_smul,← map_intCast ι,
    ← map_sub,hb,map_mul,map_pow,map_natCast,mul_comm,mul_smul,← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul,ha,smul_zero]

theorem padic_action (ι : ℤ_[p] →+* R) (primary : ∀ a : A, ∃ n : ℕ, (p^n) • a = 0)
    (x : ℤ_[p]) (f : A →+ QpZp p) :
    letI := contragredient p R A
    ι x • f = x • f := by
  apply DFunLike.ext
  intro a
  obtain ⟨n,ha⟩ := primary a
  obtain ⟨m,hm⟩ := ZMod.intCast_surjective (PadicInt.toZModPow n x)
  have hb : (p^n) • f a = 0 := by rw [← map_nsmul,ha,map_zero]
  change f (((starRingEnd R).comp ι) x • a) = (RingHom.id ℤ_[p]) x • f a
  rw [extend_integer p _ a ha x m hm.symm,map_zsmul,
    extend_integer p (RingHom.id ℤ_[p]) (f a) hb x m hm.symm]

end ECPoints.Global.Characters

#print axioms ECPoints.Global.Characters.finiteDualEquiv
#print axioms ECPoints.Global.Characters.padic_action
