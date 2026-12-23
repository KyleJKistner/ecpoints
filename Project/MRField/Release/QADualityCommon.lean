import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Nat.Cast.Basic

/-!
# A common denominator for two actions

Keep the ring relation between integral endomorphisms and linear maps.
The scalar p is central, even though neither endomorphism algebra is
assumed commutative. Only the first side needs scalar extension.
-/
noncomputable section
set_option autoImplicit false
namespace QADuality
variable {B S Q : Type*} [Ring B] [Ring S] [Ring Q]

structure Compatible (B S : Type*) [Ring B] [Ring S] where
  rel : B → S → Prop
  zero : rel 0 0
  one : rel 1 1
  add : ∀ {x y a b}, rel x a → rel y b → rel (x+y) (a+b)
  mul : ∀ {x y a b}, rel x a → rel y b → rel (x*y) (a*b)

namespace Compatible
variable (C : Compatible B S) (p : ℕ) (ι : B →+* Q)

theorem nat (n : ℕ) : C.rel (n : B) (n : S) := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero]; exact C.zero
  | succ n ih => rw [Nat.cast_succ,Nat.cast_succ];exact C.add ih C.one

def Common (x : Q) (a : S) : Prop :=
  ∃ (m : ℕ) (u : B), ι u = (p : Q)^m*x ∧ C.rel u ((p : S)^m*a)

namespace Common
variable {C p ι} {x y : Q} {a b : S}

theorem integral {u : B} (h : C.rel u a) : C.Common p ι (ι u) a :=
  ⟨0,u,by rw [pow_zero,one_mul],by rw [pow_zero,one_mul];exact h⟩

theorem one : C.Common p ι 1 1 := by
  rw [← map_one ι]
  exact integral C.one

private theorem plus (p m n : ℕ) (x y : Q) :
    ((p^n : ℕ) : Q) * ((p : Q)^m*x) + ((p^m : ℕ) : Q) * ((p : Q)^n*y) =
      (p : Q)^(m+n)*(x+y) := by
  rw [Nat.cast_pow,Nat.cast_pow,← mul_assoc,← mul_assoc,← pow_add,← pow_add,Nat.add_comm n m,mul_add]

private theorem times (p m n : ℕ) (x y : Q) :
    (p : Q)^m*x*((p : Q)^n*y) = (p : Q)^(m+n)*(x*y) := by
  rw [mul_assoc,← mul_assoc x,((Nat.cast_commute p x).pow_left n).symm.eq,pow_add,mul_assoc,mul_assoc]

theorem add (h : C.Common p ι x a) (k : C.Common p ι y b) :
    C.Common p ι (x+y) (a+b) := by
  obtain ⟨m,u,hu,ea⟩ := h
  obtain ⟨n,v,hv,eb⟩ := k
  refine ⟨m+n,((p^n : ℕ) : B)*u + ((p^m : ℕ) : B)*v,?_,?_⟩
  · exact ((map_add ι (((p^n : ℕ) : B)*u) (((p^m : ℕ) : B)*v))).trans (by
      rw [map_mul,map_mul,map_natCast,map_natCast,hu,hv,plus])
  · rw [← plus]
    exact C.add (C.mul (C.nat _) ea) (C.mul (C.nat _) eb)

theorem mul (h : C.Common p ι x a) (k : C.Common p ι y b) :
    C.Common p ι (x*y) (a*b) := by
  obtain ⟨m,u,hu,ea⟩ := h
  obtain ⟨n,v,hv,eb⟩ := k
  refine ⟨m+n,u*v,by rw [map_mul,hu,hv,times],?_⟩
  rw [← times]
  exact C.mul ea eb

theorem pow (h : C.Common p ι x a) (n : ℕ) : C.Common p ι (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem clear {u : B} (h : C.Common p ι (ι u) a) (inj : Function.Injective ι) :
    ∃ m : ℕ, C.rel (((p^m : ℕ) : B)*u) (((p^m : ℕ) : S)*a) := by
  obtain ⟨m,v,hv,e⟩ := h
  have eq : v = ((p^m : ℕ) : B)*u := inj (by rw [hv,map_mul,map_natCast,Nat.cast_pow])
  exact ⟨m,by rw [← eq,Nat.cast_pow];exact e⟩

end Common
end Compatible
end QADuality
#print axioms QADuality.Compatible.Common.add
#print axioms QADuality.Compatible.Common.mul
#print axioms QADuality.Compatible.Common.clear
