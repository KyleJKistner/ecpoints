import Selmer.ArithInvLift
import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Algebra.Prime.Defs

/-!
# The uniformizer of ℤ/pᵃ over a prime residue field

The characteristic and the generator of the reduction kernel follow
from the coefficient map. No compatibility of representative choices
between distinct precisions is needed.
-/
set_option autoImplicit false
namespace Selmer.ArithInv.Step

variable {k : Type*} [Field k] {p a : ℕ}

private theorem modulus_zero {n : ℕ} (hn : 0 < n) : (n : ZMod n) = 0 := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    change ((n+1 : ℕ) : Fin (n+1)) = 0
    rw [Fin.ext_iff,Fin.val_natCast,Fin.val_zero,Nat.mod_self]

private theorem representative {n : ℕ} (hn : 0 < n) (x : ZMod n) :
    ∃ r : ℕ, (r : ZMod n) = x := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    change Fin (n+1) at x
    exact ⟨x.val,Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt x.isLt))⟩

private theorem divides (hp : Irreducible p) (zero : (p : k) = 0) (m : ℕ)
    (hm : (m : k) = 0) : p ∣ m := by
  classical
  have h : ∃ d : ℕ, 0 < d ∧ (d : k) = 0 := ⟨p,Nat.pos_of_ne_zero hp.ne_zero,zero⟩
  let d := Nat.find h
  have hd : 0 < d ∧ (d : k) = 0 := Nat.find_spec h
  have div (i : ℕ) (hi : (i : k) = 0) : d ∣ i := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra ne
    refine Nat.find_min h (Nat.mod_lt i hd.1) ⟨Nat.pos_of_ne_zero ne,?_⟩
    rw [Nat.mod_eq_sub_mul_div,Nat.cast_sub (Nat.mul_div_le _ _),Nat.cast_mul,hd.2,
      zero_mul,hi,sub_self]
  obtain ⟨u,hu⟩ := div p zero
  rcases hp.isUnit_or_isUnit hu with h₁ | h₂
  · have e := hd.2
    rw [Nat.isUnit_iff.mp h₁,Nat.cast_one] at e
    exact (one_ne_zero e).elim
  · rw [Nat.isUnit_iff.mp h₂,mul_one] at hu
    rw [hu]
    exact div m hm

theorem primePower (hp : Irreducible p) (θ : ZMod (p ^ a) →+* k)
    (prime : ∀ x : k, ∃ m : ℕ, (m : k) = x) : Step θ (p : ZMod (p ^ a)) := by
  have hn : 0 < p ^ a := Nat.pow_pos (Nat.pos_of_ne_zero hp.ne_zero)
  have nil : (p : ZMod (p ^ a)) ^ a = 0 := by rw [← Nat.cast_pow,modulus_zero hn]
  have zero : (p : k) = 0 := by
    apply pow_eq_zero (n := a)
    rw [← map_natCast θ,← map_pow,nil,map_zero]
  constructor
  · intro x
    obtain ⟨r,rfl⟩ := prime x
    exact ⟨r,map_natCast θ _⟩
  · intro x hx
    obtain ⟨r,rfl⟩ := representative hn x
    rw [map_natCast] at hx
    obtain ⟨b,hb⟩ := divides hp zero r hx
    exact ⟨b,by rw [hb,Nat.cast_mul]⟩
  · exact ⟨a,nil⟩

end Selmer.ArithInv.Step
#print axioms Selmer.ArithInv.Step.primePower
