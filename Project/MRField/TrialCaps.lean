import MRField.TracePoint
import MRField.HistoryLaw

/-! # A fixed exponent and size allowance for all histories of bounded order -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Auxiliary
open Local Place Finset IntermediateField Frobenius Ray Primes
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n m : ℕ} [NeZero n] [NeZero m] {r : Nat.Primes}
open Primes.Cells Sites Euler Ray Symbols
variable {h : K ≤ L} {h' : K ≤ M} {s : Setup h m}
  {U X a : ℝ} {i j J : ℕ} {I : Type} [Fintype I] {t : I → FinPlace K}
open Prime.PIT CyclicTests
variable {Γ D : Type} [Group Γ] [Group D] {π : GK K →* Γ} {f : Γ →* D}
  {N : ℕ} [NeZero N] {R : Finset Nat.Primes}
variable {B : ℕ}

def period (m B : ℕ) := m * B.factorial

instance period_pos (m B : ℕ) [NeZero m] : NeZero (period m B) :=
  ⟨mul_ne_zero (NeZero.ne _) (Nat.factorial_pos B).ne'⟩

theorem period_dvd (hd : n ∣ m) (B : ℕ) : n ∣ period m B :=
  dvd_mul_of_dvd_left hd _

def allowance (s : Setup h m) (B : ℕ) (a : ℝ) : ℝ :=
  2 * (B + (s.S.card : ℝ) + |a| + 1)

theorem allowance_ge (s : Setup h m) (B : ℕ) (a : ℝ) : 2 ≤ allowance s B a := by
  unfold allowance
  linarith [abs_nonneg a,Nat.cast_nonneg (α := ℝ) B,Nat.cast_nonneg (α := ℝ) s.S.card]

theorem trial_cap (s : Setup h m) (B : ℕ) (hi : 1 ≤ i) (ht : (Fintype.card I : ℝ) ≤ a*i)
    (t : I → FinPlace K) :
    ((exclude s.S t ∅).card : ℝ) ≤ (allowance s B a)^i := by
  have h : (exclude s.S t ∅).card ≤ s.S.card + Fintype.card I := by
    rw [exclude,empty_union,← card_univ (α := I)]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  let c := (B : ℝ) + s.S.card + |a| + 1
  have hc : 1 ≤ c := by
    unfold c
    linarith [abs_nonneg a,Nat.cast_nonneg (α := ℝ) B,Nat.cast_nonneg (α := ℝ) s.S.card]
  have hh : (s.S.card : ℝ) + a*i ≤ i*c := by
    have hi' : (1:ℝ) ≤ i := Nat.one_le_cast.mpr hi
    unfold c
    linarith [mul_le_mul_of_nonneg_right (le_abs_self a) (Nat.cast_nonneg (α := ℝ) i),
      mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α := ℝ) s.S.card),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) B)]
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_add,allowance,mul_pow]
  exact (add_le_add le_rfl ht).trans (hh.trans (mul_le_mul (clock_cost i)
    (le_self_pow₀ hc (Nat.ne_of_gt hi)) (zero_le_one.trans hc) (by positivity)))

variable [Finite Γ]

theorem image_card (h' : K ≤ M) (π : GK K →* Γ) :
    Nat.card (overImage h' π) ≤ Nat.card Γ :=
  Nat.card_le_card_of_injective _ Subtype.val_injective

theorem image_period (h' : K ≤ M) (m : ℕ) (hg : Nat.card Γ ≤ B) (g : overImage h' π) :
    g ^ period m B = 1 := by
  have hd := Nat.dvd_factorial Nat.card_pos ((image_card h' π).trans hg)
  exact orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_of_dvd_right
    ((orderOf_dvd_natCard g).trans hd) _)

theorem image_bound (h' : K ≤ M) (π : GK K →* Γ)
    (s : Setup h m) (a : ℝ) (hi : 1 ≤ i) (hg : Nat.card Γ ≤ B) :
    (Nat.card (overImage h' π) : ℝ) ≤ allowance s B a ^ i := by
  apply le_trans (Nat.cast_le.mpr ((image_card h' π).trans hg))
  refine le_trans ?_ (le_self_pow₀ (one_le_two.trans (allowance_ge s B a)) (Nat.ne_of_gt hi))
  unfold allowance
  linarith [abs_nonneg a,Nat.cast_nonneg (α := ℝ) B,Nat.cast_nonneg (α := ℝ) s.S.card]

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.trial_cap
#print axioms MRField.Auxiliary.image_period
#print axioms MRField.Auxiliary.image_bound
