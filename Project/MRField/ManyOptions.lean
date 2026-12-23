import MRField.Series

/-!
# Exponentially many options survive every outgoing prescription
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sites
open Local Prime.PIT Place Primes Finset Ray
variable {K : Type} [Field K] [NumberField K]
  {L : IntermediateField ℚ ℂ} [NumberField L] [Algebra K L] [IsGalois K L]
  {v : FinPlace K} {r : Nat.Primes} {w : FinPlace L}

open Symbols Frobenius CyclicTests Real
open OAI.NumberTheory.RankCircuits.PNT
variable {I : Type} [Fintype I] {m n : ℕ} [NeZero m] [NeZero n]
  {ζ : L} {S : Finset (FinPlace K)} {t : I → FinPlace K} {α : I → Kˣ}
  {R : Finset Nat.Primes} {u z Y δ : ℝ}

open Primes.Cells Euler
variable {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {H W U : ℝ} {i j J : ℕ} {q : GK L →* G}
  {A : Type} {c : Atom K m → A} {b : A}


open Sampling
variable {D C κ a : ℝ}

section Fibre
variable {Ω F : Type} [Fintype Ω] {p : Ω → F}

theorem Law.many (h : Law p Y (width i) κ)
    (hU : U ≤ Y) (hA : Ample U (C*D) i) (hκ : κ ≤ C^i)
    (B : Finset F) (hb : B.Nonempty) :
    D^i ≤ (Nat.card {w : Ω // p w ∈ B} : ℝ) := by
  obtain ⟨hy,hs⟩ := hA Y hU
  have hl := Real.log_pos hy
  have hh := (h B hb (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩)).1
  have hc : 1 ≤ (B.card:ℝ) := by exact_mod_cast card_pos.mpr hb
  have hw := width_pos i
  rw [mul_pow] at hs
  have hx : log Y * (C^i * D^i) ≤ log Y * (C^i * Nat.card {w : Ω // p w ∈ B}) :=
    calc
      _ ≤ width i * Y / 2 := hs
      _ ≤ width i * Y * B.card / 2 := by
        exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (mul_nonneg hw.le (zero_lt_one.trans hy).le) hc) (by norm_num)
      _ ≤ _ := hh.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hκ (by positivity)) hl.le)
  have hp : 0 < κ := by
    have hc' := zero_lt_one.trans_le hc
    have hy' := zero_lt_one.trans hy
    exact pos_of_mul_pos_left (pos_of_mul_pos_right
      (lt_of_lt_of_le (by positivity) hh) hl.le) (by positivity)
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hx hl) (hp.trans_le hκ)

end Fibre

def optionCost (K : Type) [Field K] (L : IntermediateField ℚ ℂ)
    [Algebra K L] (n : ℕ) (a : ℝ) : ℝ :=
  (n:ℝ)^⌈a⌉₊ * Module.finrank K L

omit [IsGalois K L] in
theorem cost_ge : 1 ≤ optionCost K L n a := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hd : 1 ≤ (Module.finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) hd

omit [IsGalois K L] in
theorem coeff_bound (hi : 1 ≤ i) (hI : (Fintype.card I:ℝ) ≤ a*i) :
    coefficient K L I n ≤ optionCost K L n a ^ i := by
  have hd : 1 ≤ (Module.finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h₁ : 1 ≤ (Fintype.card (ZMod n)ˣ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnI : Fintype.card I ≤ ⌈a⌉₊ * i := by
    exact_mod_cast hI.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil a) (Nat.cast_nonneg i))
  rw [coefficient,optionCost,mul_pow,← pow_mul,← Nat.card_eq_fintype_card,
    Symbols.size,Nat.cast_pow]
  exact (div_le_self (by positivity) h₁).trans
    (mul_le_mul (pow_le_pow_right₀ hn hnI) (le_self_pow₀ hd (by omega))
      (by positivity) (by positivity))

end Sites
end MRField
#print axioms MRField.Sites.Law.many
