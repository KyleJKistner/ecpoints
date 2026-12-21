import Mathlib.Combinatorics.Enumerative.Partition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonvanishing of signed masses in every degree n ≥ 3

The inputs are the Euler factors in Rank Distribution §6. This file proves
the nonvanishing of their integral numerators without any field counts.
-/
namespace ECPoints.AllDegrees
open Finset

/-- Number of ways to pair up 2k selected letters. -/
def matchings (k : ℕ) : ℕ := ∏ j ∈ range k, (2*j+1)

/-- The signed archimedean numerator scaled by n!, up to a global sign. -/
def arch (n : ℕ) : ℤ :=
  ∑ k ∈ range (n / 2 + 1), (-1 : ℤ)^k * ↑(n.choose (2*k) * matchings k)

/-- If p divides m, all intermediate binomial coefficients of index
strictly between 0 and p are multiples of p. -/
theorem small_index {p m i : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hi : 0 < i) (hip : i < p) : p ∣ m.choose i := by
  cases m with
  | zero => simp [Nat.choose_eq_zero_of_lt hi]
  | succ m =>
    cases i with
    | zero => omega
    | succ i =>
      have h := dvd_mul_of_dvd_left hd (m.choose i)
      rw [Nat.succ_mul_choose_eq] at h
      exact (hp.dvd_mul.mp h).resolve_right (Nat.not_dvd_of_pos_of_lt hi hip)

/-- Choose the odd member of the consecutive pair n−1,n. -/
theorem prime_witness {n : ℕ} (hn : 3 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p ∣ n ∨ p ∣ n-1) := by
  let m := if n % 2 = 1 then n else n - 1
  have hm : m % 2 = 1 ∧ 3 ≤ m := by unfold m; split <;> omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have h2 : p ≠ 2 := by rintro rfl; omega
  refine ⟨p, hp, hp.odd_of_ne_two h2, ?_⟩
  unfold m at hd
  split at hd
  · exact Or.inl hd
  · exact Or.inr hd

/-- Any nonempty collection of transpositions has coefficient divisible
by this same p. For 2k ≥ p the pairing count already does the job. -/
theorem coeff_dvd {p n k : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ n ∨ p ∣ n-1) (hn : 3 ≤ n) (hk : 0 < k) :
    p ∣ n.choose (2*k) * matchings k := by
  by_cases h : p ≤ 2*k
  · obtain ⟨a, e⟩ := ho
    have ha : a ∈ range k := mem_range.mpr (by omega)
    have hpa : 2*a+1 = p := by omega
    apply dvd_mul_of_dvd_right
    rw [← hpa]
    exact dvd_prod_of_mem (fun j => 2*j+1) ha
  apply dvd_mul_of_dvd_left
  rcases hd with h₁ | h₂
  · exact small_index hp h₁ (by omega) (by omega)
  · rw [show n = (n-1).succ by omega, show 2*k = (2*k-1).succ by omega,
      Nat.choose_succ_succ]
    exact dvd_add (small_index hp h₂ (by omega) (by omega))
      (small_index hp h₂ (by omega) (by omega))

theorem arch_ne_zero {n : ℕ} (hn : 3 ≤ n) : arch n ≠ 0 := by
  obtain ⟨p, hp, ho, hd⟩ := prime_witness hn
  have h : (p : ℤ) ∣ arch n - 1 := by
    rw [arch, sum_range_succ']
    simp only [mul_zero, Nat.choose_zero_right, show matchings 0 = 1 by simp [matchings],
      one_mul, Nat.cast_one, pow_zero, add_sub_cancel_right]
    apply dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr
      (coeff_dvd hp ho hd hn (Nat.succ_pos i))) _
  intro e
  rw [e, zero_sub, dvd_neg] at h
  exact hp.not_dvd_one (by exact_mod_cast h)


open Nat.Partition

/-- This covers both the distinct-part expansion for one multiplicative
sign and the unrestricted expansion for an even number of such signs.
Multiplication by q^(n−1) clears the denominators. -/
def localNumerator {n : ℕ} (s : Finset n.Partition) (q : ℕ) (weight : n.Partition → ℤ) :=
  ∑ l ∈ s, weight l * (q : ℤ)^(l.parts.card - 1)

/-- The one-part partition is the only term that survives modulo q. -/
theorem local_ne_zero {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (s : Finset n.Partition) (weight : n.Partition → ℤ)
    (hs : indiscrete n ∈ s) (hw : IsUnit (weight (indiscrete n))) :
    localNumerator s q weight ≠ 0 := by
  have hc := indiscrete_parts (n := n) (by omega)
  have hd : (q : ℤ) ∣ localNumerator s q weight - weight (indiscrete n) := by
    unfold localNumerator
    rw [← sum_erase_add _ _ hs, hc, Multiset.card_singleton, Nat.sub_self,
      pow_zero, mul_one, add_sub_cancel_right]
    apply dvd_sum
    intro l hl
    apply dvd_mul_of_dvd_right
    apply dvd_pow_self
    have he := (mem_erase.mp hl).1
    have hsum := l.parts_sum
    have h₀ : l.parts.card ≠ 0 := by
      intro e
      rw [Multiset.card_eq_zero.mp e, Multiset.sum_zero] at hsum
      omega
    have h₁ : l.parts.card ≠ 1 := by
      intro e
      obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp e
      rw [hb, Multiset.sum_singleton] at hsum
      exact he (Nat.Partition.ext (hb.trans (hsum ▸ hc.symm)))
    omega
  intro e
  rw [e, zero_sub, dvd_neg] at hd
  have hunit : (q : ℤ) ∣ 1 := dvd_trans hd hw.dvd
  have hq1 : q ∣ 1 := by exact_mod_cast hunit
  have := Nat.dvd_one.mp hq1
  omega

/-- A single split or nonsplit multiplicative prime. The base sign is
already divided out. Its square is 1. -/
theorem multiplicative_ne_zero {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (η : ℤ)
    (hη : IsUnit η) :
    localNumerator (distincts n) q (fun l => (-η)^(l.parts.card + 1)) ≠ 0 := by
  apply local_ne_zero hn hq
  · simp [distincts, indiscrete_parts (n := n) (by omega)]
  · exact (hη.neg).pow _

/-- A general finite product transfer, allowing at each place a different
number of curves with multiplicative reduction. -/
theorem bias {n : ℕ} (hn : 3 ≤ n) (s : Finset ℕ) (μ : ℕ → ℝ)
    (loc : ∀ q ∈ s, 2 ≤ q ∧ ∃ (t : Finset n.Partition) (w : n.Partition → ℤ) (D : ℝ),
       indiscrete n ∈ t ∧ IsUnit (w (indiscrete n)) ∧ D ≠ 0 ∧
       μ q = (localNumerator t q w : ℝ) / D)
    (a : ℝ) (ha : a ≠ 0) (P : ℝ)
    (formula : P = (1 - (arch n : ℝ) / a * ∏ q ∈ s, μ q) / 2) :
    P ≠ 1 / 2 := by
  have hprod : ∏ q ∈ s, μ q ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro q hq
    obtain ⟨hq', t, w, D, ht, hw, hd, e⟩ := loc q hq
    rw [e]
    exact div_ne_zero (by exact_mod_cast local_ne_zero (by omega) hq' t w ht hw) hd
  have harch : (arch n : ℝ) ≠ 0 := by exact_mod_cast arch_ne_zero hn
  rw [formula, ne_eq, div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)]
  exact fun h => mul_ne_zero (div_ne_zero harch ha) hprod (sub_eq_self.mp h)

end ECPoints.AllDegrees
