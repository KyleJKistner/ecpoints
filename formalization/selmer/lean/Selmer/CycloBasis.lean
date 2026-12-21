import Selmer.CycloScalar
import Mathlib.Algebra.BigOperators.Fin

/-!
# A power basis over the finite cyclic scalar ring

An expansion modulo π^(p−1) supplies a full block of p-adic digits.
Ramification lets us repeat the block. Equality of finite cardinalities
proves uniqueness, even though the coefficient ring has zero divisors.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Cyclo.Data
open Module

variable {J k : Type*} [CommRing J] [StarRing J] [Field k] {p : ℕ}
  (A : Data J k p) (hp : Irreducible p) [Finite k] (size : Nat.card k = p)

include hp size in
theorem expand_pi (d : ℕ) (x : J) :
    ∃ (v : Fin d → ℤ) (y : J), x = (∑ i, (v i : J) * A.π ^ i.val) + A.π ^ d * y := by
  induction d generalizing x with
  | zero => exact ⟨0,x,by simp⟩
  | succ d ih =>
    obtain ⟨a,z,rfl⟩ := A.digits (A.prime hp size) x
    obtain ⟨v,y,rfl⟩ := ih z
    refine ⟨Fin.cons a v,y,?_⟩
    rw [Fin.sum_univ_succ,Fin.cons_zero,Fin.val_zero,pow_zero,mul_one,
      pow_succ' A.π d,mul_add,Finset.mul_sum,← add_assoc,← mul_assoc]
    apply congrArg (· + _)
    apply congrArg (a + · : J → J)
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.cons_succ,Fin.val_succ,pow_succ']
    ring

include hp size in
theorem expand_p (n : ℕ) (x : J) :
    ∃ (v : Fin (p-1) → ℤ) (y : J), x = (∑ i, (v i : J) * A.π ^ i.val) + (p : J) ^ n * y := by
  induction n generalizing x with
  | zero => exact ⟨0,x,by simp⟩
  | succ n ih =>
    obtain ⟨v,z,rfl⟩ := A.expand_pi hp size (p-1) x
    obtain ⟨c,hc⟩ := (A.ramification hp).dvd'
    obtain ⟨u,y,hu⟩ := ih (c * z)
    refine ⟨fun i => v i + p * u i,y,?_⟩
    rw [hc,mul_assoc,hu,mul_add,Finset.mul_sum,← add_assoc,← Finset.sum_add_distrib,pow_succ',
      ← mul_assoc]
    apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring

/-- The coordinate map for 1, π, ..., π^(p−2). -/
def encode (n : ℕ) (v : Fin (p-1) → ZMod (p ^ n)) : A.R ((p-1)*n) :=
  ∑ i, A.scalar hp n (v i) * A.fJ ((p-1)*n) A.π ^ i.val

include size in
theorem encode_onto (n : ℕ) : Function.Surjective (A.encode hp n) := by
  intro x
  obtain ⟨z,rfl⟩ := A.onto _ x
  obtain ⟨v,y,rfl⟩ := A.expand_p hp size n z
  refine ⟨fun i => (v i : ZMod (p ^ n)),?_⟩
  rw [map_add, (A.ker_p hp n _).mpr (dvd_mul_right _ _),add_zero,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_intCast,map_mul,map_intCast,map_pow]

include size in
theorem encode_bijective (n : ℕ) : Function.Bijective (A.encode hp n) := by
  letI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  apply (A.encode_onto hp size n).bijective_of_nat_card_le
  rw [Nat.card_fun,A.card,size,Nat.card_eq_fintype_card (α := ZMod (p ^ n)), ZMod.card,
    Nat.card_eq_fintype_card (α := Fin (p-1)),Fintype.card_fin,← pow_mul,Nat.mul_comm]

def coordinates (n : ℕ) :
    letI : Module (ZMod (p ^ n)) (A.R ((p-1)*n)) := Module.compHom _ (A.scalar hp n)
    (Fin (p-1) → ZMod (p ^ n)) ≃ₗ[ZMod (p ^ n)] A.R ((p-1)*n) := by
  letI : Module (ZMod (p ^ n)) (A.R ((p-1)*n)) := Module.compHom _ (A.scalar hp n)
  let f : (Fin (p-1) → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] A.R ((p-1)*n) :=
    { toFun := A.encode hp n
      map_add' := fun x y => by
        simp only [encode,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
      map_smul' := fun c x => by
        change A.encode hp n (c • x) = A.scalar hp n c * A.encode hp n x
        simp only [encode,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc] }
  exact LinearEquiv.ofBijective f (A.encode_bijective hp size n)

end Selmer.Cyclo.Data

#print axioms Selmer.Cyclo.Data.expand_pi
#print axioms Selmer.Cyclo.Data.expand_p
#print axioms Selmer.Cyclo.Data.encode_bijective
#print axioms Selmer.Cyclo.Data.coordinates
