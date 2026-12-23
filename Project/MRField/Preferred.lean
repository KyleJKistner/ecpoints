import MRField.Letter

/-!
# A positive subweight of full-order labels

Outside residue characteristic p, every prime with all p^a choices
admits a label of order p^a. This uses only the count of labels at two
successive exponents.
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

theorem large_order [NeZero n] (h : 0 < m) (hl : m < n)
    (ht : ¬ v.resPrime.val ∣ n) (ht' : ¬ v.resPrime.val ∣ m)
    (hd : n ∣ v.asIdeal.absNorm - 1) :
    ∃ a : Letter n v, a.val.val ^ m ≠ 1 := by
  have : NeZero m := ⟨h.ne'⟩
  have hc : Fintype.card (Alphabet m v) < Fintype.card (Alphabet n v) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,alphabet_size h.ne',
      alphabet_size (NeZero.ne n),Tame.enough _ (NeZero.ne n) ht hd]
    exact lt_of_le_of_lt (choices_bounds v h.ne' ht').2 hl
  by_contra! hb
  have hpow (a : Alphabet n v) : a.val ^ m = 1 := by
    by_cases he : a = 1
    · rw [he]
      exact one_pow _
    exact hb ⟨a,he⟩
  let f : Alphabet n v → Alphabet m v :=
    fun a => ⟨a.val,(alphabet_iff h.ne' _).mpr (hpow a)⟩
  exact Fintype.not_injective_of_card_lt f hc fun _ _ he => Subtype.ext (congrArg (fun a : Alphabet m v => a.val) he)

theorem preferred {p a : ℕ} (hp : p.Prime) (ht : ¬ v.resPrime.val ∣ p^(a+1))
    (hd : p^(a+1) ∣ v.asIdeal.absNorm - 1) :
    ∃ x : Letter (p^(a+1)) v, orderOf x.val.val = p^(a+1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x,hx⟩ := large_order (pow_pos hp.pos a)
    (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self a)) ht
    (fun h => ht (h.trans (pow_dvd_pow _ (Nat.le_succ a)))) hd
  have he := (alphabet_iff (pow_ne_zero (a+1) hp.ne_zero) x.val.val).mp x.val.property
  obtain ⟨i,hi,hi'⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one he)
  refine ⟨x,hi'.trans ?_⟩
  have hl : ¬ i ≤ a := by
    intro h
    exact hx (orderOf_dvd_iff_pow_eq_one.mp (hi'.symm ▸ pow_dvd_pow p h))
  rw [show i = a+1 by omega]

end Ray
end MRField
#print axioms MRField.Ray.preferred
