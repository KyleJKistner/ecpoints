import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Log

/-! # One unit of rank saving from a strict inclusion of finite local images -/
namespace MRField
set_option autoImplicit false
theorem rank_drift {p b c r t u v : ℕ} (hp : p.Prime) (hb : b = p ^ Nat.log p b)
    (hc : c = p ^ Nat.log p c) (h : p ^ t * u = p ^ r * v)
    (hu : b ≤ u) (hv : v ≤ c) (e : Bool) (hs : e = true → v < c) :
    (t : ℤ) ≤ r + ((c.factorization p : ℤ) - b.factorization p) - (if e then 1 else 0) := by
  have hw (a : ℕ) (ha : a = p ^ Nat.log p a) : a.factorization p = Nat.log p a := by
    have h' := congrArg (fun n : ℕ => n.factorization p) ha
    simpa only [hp.factorization_pow,Finsupp.single_eq_same] using h'
  rw [hw _ hb,hw _ hc]
  have h₁ : p^(t + Nat.log p b) ≤ p^r * v := by
    rw [pow_add,← hb,← h]
    exact Nat.mul_le_mul_left _ hu
  have h₂ : p^(r + Nat.log p c) = p^r * c := by rw [pow_add,← hc]
  cases e
  · have he := (Nat.pow_le_pow_iff_right hp.one_lt).mp
      (h₁.trans ((Nat.mul_le_mul_left _ hv).trans_eq h₂.symm))
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  · have he := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (h₁.trans_lt
      ((Nat.mul_lt_mul_of_pos_left (hs rfl) (pow_pos hp.pos r)).trans_eq h₂.symm))
    simp only [↓reduceIte]
    omega

end MRField
#print axioms MRField.rank_drift
