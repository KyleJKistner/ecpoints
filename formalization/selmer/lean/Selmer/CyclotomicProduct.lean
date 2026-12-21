import Selmer.Inflation

/-!
# The exact power of the cyclotomic uniformizer
An elementary character-sum argument in an integral domain.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Cyclotomic
open Finset

variable {O : Type*} [CommRing O] [IsDomain O]

def geom (x : O) (n : ℕ) := ∑ j ∈ range n, x^j

omit [IsDomain O] in
theorem geom_sub (x : O) (n : ℕ) : (1-x) * geom x n = 1-x^n := by
  unfold geom
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

omit [IsDomain O] in
theorem red_geom {A : Type*} [CommRing A] (ρ : O →+* A) {x : O} (h : ρ x = 1)
    (n : ℕ) : ρ (geom x n) = n := by
  simp [geom,h]

def factor (x : O) (m : ℕ) := ∏ j ∈ range m, geom x (j+1)

def average (x : O) (q t h : ℕ) :=
  ∑ r ∈ range q, (x^h)^r * ∏ j ∈ range t, (1 - x^(r+(j+1)))

omit [IsDomain O] in
theorem step (x : O) (q t h : ℕ) :
    average x q (t+1) h = average x q t h - x^(t+1) * average x q t (h+1) := by
  unfold average
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [prod_range_succ, pow_add x r (t+1), pow_succ x h, mul_pow]
  ring

variable {x : O} {q : ℕ}

/-- All intermediate nonconstant frequencies are still below q. -/
theorem vanish (hx : x^q=1) (primitive : ∀ a : ℕ, 0 < a → a < q → x^a ≠ 1)
    (t h : ℕ) (pos : 0 < h) (lt : h+t < q) : average x q t h = 0 := by
  induction t generalizing h with
  | zero =>
    have hp := primitive h pos (by simpa using lt)
    have u := geom_sub (x^h) q
    rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow, sub_self] at u
    have g := (mul_eq_zero.mp u).resolve_left (sub_ne_zero.mpr hp.symm)
    simpa [average, geom] using g
  | succ t ih =>
    rw [step, ih h pos (by omega), ih (h+1) (by omega) (by omega), mul_zero, sub_zero]


theorem total (hx : x^q=1) (primitive : ∀ a : ℕ, 0 < a → a < q → x^a ≠ 1)
    (t : ℕ) (lt : t < q) : average x q t 0 = (q : O) := by
  induction t with
  | zero => simp [average]
  | succ t ih =>
    rw [step, vanish hx primitive t 1 (by omega) (by omega),
      mul_zero, sub_zero, ih (by omega)]

theorem product {m : ℕ} (hx : x^(m+1)=1)
    (primitive : ∀ a : ℕ, 0 < a → a < m+1 → x^a ≠ 1) :
    (1-x)^m * factor x m = ((m+1 : ℕ) : O) := by
  have u := total hx primitive m (Nat.lt_succ_self m)
  unfold average at u
  rw [sum_eq_single 0] at u
  · simpa only [Nat.zero_add, pow_zero, one_mul, ← geom_sub,
      prod_mul_distrib, prod_const, card_range, factor] using u
  · intro r hr hn
    have lt := mem_range.mp hr
    have he : m-r < m := by omega
    have ei : r + (m-r+1) = m+1 := by omega
    rw [prod_eq_zero (mem_range.mpr he) (by rw [ei, hx, sub_self]),mul_zero]
  · simp

omit [IsDomain O] in
theorem red_factor {F : Type*} [Field F] {m : ℕ}
    (ρ : O →+* F) (h : ρ x = 1)
    (ch : ∀ a : ℕ, 0 < a → a < m+1 → (a : F) ≠ 0) :
    ρ (factor x m) ≠ 0 := by
  rw [factor, map_prod]
  apply prod_ne_zero_iff.mpr
  intro a ha
  rw [red_geom ρ h]
  exact ch _ (Nat.succ_pos _) (Nat.succ_lt_succ (mem_range.mp ha))

end Selmer.Cyclotomic

#print axioms Selmer.Cyclotomic.product
#print axioms Selmer.Cyclotomic.red_factor
