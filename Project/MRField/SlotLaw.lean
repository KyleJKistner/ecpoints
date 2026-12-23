import MRField.Observed
import MRField.CoverBudget

/-!
# From a uniform row estimate to the joint law on a moving slot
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
variable {A : Type} {c : Atom K m → A} {U : ℝ} {i j : ℕ} {b : A}

variable {X a₀ b₀ : ℝ} {J : ℕ} {P : A → Prop} {T : Finset (Key K m A)}

variable {H W : ℝ} {B x : ℕ}

abbrev Opening (c : Atom K m → A) (S : Finset (FinPlace K)) (U : ℝ)
    (i j : ℕ) (b : A) := Word.option (tag c U i) (good S) (Sum.inr (j,b))

variable [Fintype (Opening c S U i j b)]

theorem option_sample (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (h : ∀ r ∉ R, Safe S t L n r) (ha : ∀ d, Pole S (t d) (α d))
    (hu : 0 < U) (hb : ∀ a, c a = b ↔ cleanLetter L n a)
    (hs : ∀ v ∈ S, v.resPrime ∈ R)
    (he : ∀ a : Atom K m, tag c U i a = Sum.inr (j,b) → good S a → a.1.resPrime ∉ R)
    (B : Finset (GroupOf I n)) (f : GroupOf I n → ℝ) :
    sample (groupMap hζ (algebraMap K L) α) n (gate B f) R (endpt U i j) (width i) =
      coefficient K L I n * aggregate (atSlot n α : Opening c S U i j b → _) B f := by
  have hf : gate B f = (gate B f ∘ code n) ∘ values := by
    ext x
    simp
  let e := optionEquiv hu i j hb hs he
  rw [sample,← Cells.step, hf,total hζ hn hd h ha,aggregate,← e.sum_comp]
  rfl

theorem option_law (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (h : ∀ r ∉ R, Safe S t L n r) (ha : ∀ d, Pole S (t d) (α d))
    (hu : 0 < U) (hb : ∀ a, c a = b ↔ cleanLetter L n a)
    (hs : ∀ v ∈ S, v.resPrime ∈ R)
    (he : ∀ a : Atom K m, tag c U i a = Sum.inr (j,b) → good S a → a.1.resPrime ∉ R)
    (ht : Function.Injective t) (ht' : ∀ d, t d ∉ S)
    (hc : ∀ d, Clear L (t d).resPrime)
    (hg : (Fintype.card (GroupOf I n) : ℝ) ≤ W^i)
    (hr : primeCost R ≤ W^i) (hr' : (R.card:ℝ) ≤ W^i)
    (hy : edge H (i/J) ≤ U) (hE : Estimate L n H W J i) :
    Law (atSlot n α : Opening c S U i j b → _) (endpt U i j) (width i)
      (coefficient K L I n) := by
  let q := groupMap hζ (algebraMap K L) α
  have hq : IsLocallyConstant q := groupMap_lc _ _ _
  have htq : Function.Surjective q := groupMap_onto hζ _ ht ht' ha hc
  obtain ⟨M,hM,hm⟩ := intermediate hq ⊥
  have hR : Avoid M R := fun r h' => (h _ h').extension ha hm
  intro B hB f hf
  have hh := hE _ (hy.trans (lower hu i j)) _ q hq htq Symbols.exponent hg M hm R hR hr hr' B hB f hf
  dsimp only [q] at hh
  rw [option_sample hζ hn hd h ha hu hb hs he,option_sample hζ hn hd h ha hu hb hs he,
      aggregate_count] at hh
  have hx := coeff_pos (K := K) (L := L) (I := I) (n := n)
  refine ⟨hh.1,pos_of_mul_pos_right hh.2.1 hx.le,?_⟩
  rw [mul_div_mul_left _ _ hx.ne'] at hh
  exact hh.2.2

end Sites
end MRField
#print axioms MRField.Sites.option_law
