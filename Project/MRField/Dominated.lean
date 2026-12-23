import MRField.Shaped

/-!
# Comparing the product sample and the conductor count
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Finset Real Prime.PIT
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {n : ℕ} {S D : Finset (FinPlace K)}

open Euler Ray

variable {p m : ℕ} [hp : Fact p.Prime]

def rejected (f : K →+* L) (S : Finset (FinPlace K)) (n : ℕ) [NeZero n] (Y H a b : ℝ)
    (J i : ℕ) :=
  {z ∈ samples S n Y | ¬ Shape f (domain S Y) H a b J i z.2}

theorem dominated (f : K →+* L) {ζ : L} (hz : IsPrimitiveRoot ζ (p^(m+1)))
    (hs : Regular (p^(m+1)) S) :
    ∃ (B : ℕ) (C H a b : ℝ), 0 < B ∧ 0 < C ∧ 2 ≤ H ∧ 0 < a ∧ 0 < b ∧
      ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      ((samples S (p^(m+1)) (2*x)).ncard : ℝ) ≤ C * total K (p^(m+1)) x ∧
      ((rejected f S (p^(m+1)) (2*x) H a b J (depth H ((x:ℝ)/B))).ncard : ℝ) ≤
        ε * total K (p^(m+1)) x := by
  have hn : 1 < p^(m+1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero m)
  obtain ⟨B,hB,hl⟩ := lower_count hs (zero_lt_one.trans hn).ne'
  let T := 2 * (B:ℝ)
  have ht : 1 ≤ T := by
    have hb : (1:ℝ) ≤ B := Nat.one_le_cast.mpr hB
    unfold T
    linarith
  obtain ⟨C,hC,hU⟩ := sample_comparison hn hs ht
  obtain ⟨H,a,b,hh,ha,hb,h⟩ := shapes f hz hs ht
  refine ⟨B,C,H,a,b,hB,hC,hh,ha,hb,fun J hj ε he => ?_⟩
  have he' : Tendsto (fun x : ℕ => (x:ℝ)/B) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  filter_upwards [he'.eventually hU,he'.eventually (h J hj ε he)] with x hX hY
  let X := (x:ℝ)/B
  change ((samples S (p^(m+1)) (T*X)).ncard : ℝ) ≤ _ at hX
  have ht' : T*X = 2*x := by unfold T X; field_simp
  rw [← ht']
  obtain ⟨hd,hf,hD⟩ := scaled_domain S (by unfold X; positivity : 0 ≤ X) ht
  have hl' := hl x _ hd
  refine ⟨hX.trans (mul_le_mul_of_nonneg_left hl' hC.le),?_⟩
  specialize hY _ hd hf hD
  rw [rejected,support_event S (p^(m+1)) (T*X) (fun z => ¬ Shape f (domain S (T*X))
    H a b J (depth H X) z)]
  refine (mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg (allowed S (p^(m+1))).ncard)).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hl' he.le))

end Primes
end MRField
#print axioms MRField.Primes.dominated
