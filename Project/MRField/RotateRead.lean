import MRField.PrimitiveRead

/-!
# Parametrization of all local letters of a prescribed order

Choosing a generator identifies the exact-order letters with the units
of the exponent ring, also when the ambient alphabet is larger.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Finset Place Idele
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
  {S D : Finset (FinPlace K)} {v : FinPlace K}

variable {u : Set Nat.Primes} {ψ : Hecke K} {x : Idele K}

abbrev Exact (v : FinPlace K) (m n : ℕ) :=
  {a : Letter m v // orderOf a.val.val = n}

variable {χ : Alphabet n v}

theorem rotate_order (h : orderOf χ.val = n) (b : (ZMod n)ˣ) :
    orderOf (χ.val ^ b.val.val) = n := by
  have hc : Nat.Coprime (orderOf χ.val) b.val.val := by
    rw [h]; exact (ZMod.val_coe_unit_coprime b).symm
  exact hc.orderOf_pow.trans h

def oriented (hn : 1 < n) (hm : m ≠ 0) (hd : n ∣ m)
    (h : orderOf χ.val = n) (b : (ZMod n)ˣ) : Exact v m n := by
  have ho := rotate_order h b
  have h₁ := orderOf_dvd_iff_pow_eq_one.mp
    (show orderOf (χ.val ^ b.val.val) ∣ m by rwa [ho])
  let c : Alphabet m v := ⟨_,(alphabet_iff hm _).mpr h₁⟩
  have hne : c ≠ 1 := by
    intro e
    have he : χ.val ^ b.val.val = 1 := congrArg Subtype.val e
    rw [he,orderOf_one] at ho
    exact hn.ne ho
  exact ⟨⟨c,hne⟩,ho⟩

theorem oriented_eq (hn : 1 < n) (hm : m ≠ 0) (hd : n ∣ m)
    (h : orderOf χ.val = n) (b : (ZMod n)ˣ) :
    (oriented hn hm hd h b).val.val.val = χ.val ^ b.val.val := rfl

theorem oriented_bijective [NeZero n] (hn : 1 < n) (hm : m ≠ 0) (hd : n ∣ m)
    (h : orderOf χ.val = n) (hk : χ.val.ker = modulus n v) :
    Function.Bijective (oriented hn hm hd h) := by
  have hp : 0 < orderOf χ.val := by rw [h]; omega
  have hf := orderOf_pos_iff.mp hp
  constructor
  · intro a b he
    have e : χ.val ^ a.val.val = χ.val ^ b.val.val :=
      congrArg (fun x : Exact v m n => x.val.val.val) he
    rw [hf.pow_eq_pow_iff_modEq,h,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at e
    exact Units.ext e
  intro a
  have hχ : a.val.val.val ∈ Alphabet n v := (alphabet_iff (NeZero.ne _) _).mpr
    (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq a.prop))
  obtain ⟨d,he⟩ := (all_powers (NeZero.ne _) χ hk).2 ⟨_,hχ⟩
  change χ.val ^ d = a.val.val.val at he
  have hre : orderOf (χ.val ^ d) = orderOf χ.val := by rw [he,h,a.prop]
  rw [IsOfFinOrder.orderOf_pow χ.val d hf,Nat.div_eq_self] at hre
  have hc : Nat.Coprime d n := by rw [← h]; exact Nat.coprime_comm.mp (hre.resolve_left hp.ne')
  refine ⟨ZMod.unitOfCoprime d hc,Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
  rw [oriented_eq,← he,hf.pow_eq_pow_iff_modEq,h,← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val]
  rfl

def enumerate [NeZero n] (hn : 1 < n) (hm : m ≠ 0) (hd : n ∣ m)
    (h : orderOf χ.val = n) (hk : χ.val.ker = modulus n v) :
    (ZMod n)ˣ ≃ Exact v m n :=
  Equiv.ofBijective _ (oriented_bijective hn hm hd h hk)

end Ray
end MRField
#print axioms MRField.Ray.enumerate
