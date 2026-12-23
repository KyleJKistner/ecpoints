import MRField.OtherPlaces
import MRField.ReadyTrials

/-!
# Controlling the excluded rational primes and the Kummer degree

The constants are fixed before the number of slots grows.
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

theorem card_exclude :
    (exclude S t R).card ≤ R.card + S.card + Fintype.card I := by
  unfold exclude
  exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl card_image_le)) (card_image_le.trans_eq card_univ))

theorem count_cost (hh : 2 ≤ H)
    (h : ∀ r ∈ R, (r.val : ℝ) ≤ edge H (i+2)) :
    primeCost R ≤ (R.card:ℝ) * (4*log H * 2^i) := by
  unfold primeCost
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun r hr => ?_
  have hl := log_cap (show (0:ℝ) < r.val by exact_mod_cast r.prop.pos) (h r hr)
  unfold logp
  rw [pow_succ] at hl
  linarith

theorem cost_caps (hh : 2 ≤ H) (ha : 0 < a₀) (hw : 2 ≤ W)
    (hw₁ : (R.card:ℝ) + (S.card:ℝ) + a₀ ≤ W)
    (hw₂ : 4*log H ≤ W)
    (hw₃ : (n:ℝ)^⌈a₀⌉₊ ≤ W) (hi : 1 ≤ i)
    (h : ∀ r ∈ exclude S t R, (r.val : ℝ) ≤ edge H (i+2))
    (ht : (Fintype.card I:ℝ) ≤ a₀*i) :
    (Fintype.card (GroupOf I n):ℝ) ≤ (W^4)^i ∧
    primeCost (exclude S t R) ≤ (W^4)^i ∧ ((exclude S t R).card:ℝ) ≤ (W^4)^i := by
  have hw' := one_lt_two.trans_le hw
  have hw₀ := zero_lt_one.trans hw'
  have hi' : W ≤ W^i := le_self_pow₀ hw'.le (by omega)
  have hi₂ : (2:ℝ)^i ≤ W^i := pow_le_pow_left₀ (by norm_num) hw _
  have hx : 1 ≤ (W:ℝ)^i := one_le_pow₀ hw'.le
  have hnI : Fintype.card I ≤ ⌈a₀⌉₊ * i := by
    exact_mod_cast ht.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil a₀) (Nat.cast_nonneg i))
  have hI := (clock_cost i).trans hi₂
  have hs : ((exclude S t R).card:ℝ) ≤ (W^i)^2 := by
    have h₁ : ((exclude S t R).card:ℝ) ≤ (R.card:ℝ) + (S.card:ℝ) + (Fintype.card I:ℝ) := by
      exact_mod_cast card_exclude (S := S) (R := R) (t := t)
    rw [sq]
    refine h₁.trans ((le_trans ?_ (mul_le_mul_of_nonneg_right (hw₁.trans hi') (zero_le_one.trans hx))))
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) hx)
      (ht.trans (mul_le_mul_of_nonneg_left hI ha.le))
  rw [← Nat.card_eq_fintype_card,Symbols.size,Nat.cast_pow,← pow_mul,mul_comm 4,pow_mul]
  refine ⟨?_,(count_cost hh h).trans ?_,hs.trans (pow_le_pow_right₀ hx (by decide))⟩
  · have hp : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.one_le
    refine (pow_le_pow_right₀ hp hnI).trans ?_
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hw₃ i).trans (le_self_pow₀ hx (by decide))
  · have hl' := log_nonneg (one_lt_two.trans_le hh).le
    rw [show (4:ℕ) = 2+2 from rfl,pow_add]
    refine mul_le_mul hs ?_ (by positivity) (by positivity)
    rw [sq]
    exact mul_le_mul (hw₂.trans hi') hi₂ (by positivity) (by positivity)

theorem scaled_cap (hh : 2 ≤ H) (hB : 0 < B) (hx : (2:ℝ)*B ≤ edge H (i+1))
    (he : i = Sampling.steps H B x) :
    2 * (x:ℝ) ≤ edge H (i+2) := by
  have hd : (x:ℝ)/B < edge H (i+1) := he.symm ▸ depth_lt (one_lt_two.trans_le hh) _
  rw [edge_sq H (i+1),sq]
  calc
    _ = 2*(B:ℝ)*(x/B) := by field_simp
    _ ≤ _ := mul_le_mul hx hd.le (by positivity)
      ((zero_lt_one.trans (one_lt_two.trans_le hh)).le.trans (edge_ge (one_lt_two.trans_le hh).le _))

end Sites
end MRField
#print axioms MRField.Sites.cost_caps
