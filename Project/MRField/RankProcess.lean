import MRField.ProductHistory

/-!
# A rank test usable directly on the prime product

Only a lower estimate for the dual dimension is needed. The excess
above the cumulative score is what triggers the scalar tests.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
namespace MRField.Sampling.Uniform
open Finset Function MRChecks MRChecks.Quotas MRChecks.Histories
open scoped Classical BigOperators
variable {I H : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)]

open MRChecks.Balance
variable {J : Type} [Fintype J]
  (P : Bounds) (N : J → ℕ) (score : H → J → ℝ)
  (split : J → ℝ) (outside : H → ℝ) (f : ℕ → J)
  (rank : H → ℕ → (∀ i, X i) → ℝ)
  (dim : H → ℕ) (lower : H → Finset H) (top : H)

def running (U : H) (i : ℕ) : ℝ := outside U + ∑ t ∈ range i, score U (f t)

def process : Process (∀ i, X i) H where
  weight _ := 1 / (Fintype.card (∀ i, X i) : ℝ)
  live _ _ := true
  rank := rank
  dual U i x := rank U i x - running score outside f U i - P.D
  lower := lower

structure Inputs : Prop where
  depth : dim top < P.depth
  less : ∀ U, ∀ V ∈ lower U, dim V < dim U
  limit : ∀ U, (lower U).card ≤ P.branches
  start : ∀ U x, rank U 0 x ≤ P.R * size N + P.D
  inc : ∀ U i, i < size N → ∀ x, rank U (i+1) x ≤ rank U i x + P.D
  one : ∀ U i, i < size N → ∃ j : I,
    (∀ x y, rank U i (update x j y) = rank U i x) ∧
    ∀ x, P.M + running score outside f U i + P.D ≤ rank U i x →
      (∀ V ∈ lower U, P.M + rank V i x ≤ rank U i x) →
      prob (fun y : X j => ¬ rank U (i+1) (update x j y) ≤
        rank U i x + net score split U (f i)) ≤ tolerance P

variable {P N score split outside f rank dim lower top}

theorem Data_of_inputs (h : Inputs P N score split outside f rank dim lower top) :
    ResidualTail.Data P N score split outside f
      (process P score outside f rank lower) dim top := by
  refine ⟨h.depth,h.less,h.limit,fun _ => by simp only [process]; positivity,?_,h.start,?_⟩
  · simp only [process,sum_const,card_univ,nsmul_eq_mul,mul_one_div]
    exact le_of_eq (div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
  intro U i hi
  obtain ⟨j,hb,ht⟩ := h.one U i hi
  refine ⟨_,inferInstanceAs (Fintype (∀ i, X i)),inferInstance,other j,fun r => ?_⟩
  apply make_history j (fun _ => rfl) (fun _ => rfl) hb (h.inc U i hi)
  · intro w
    change rank U i w - (rank U i w - running score outside f U i - P.D) ≤
      running score outside f U i + P.D
    linarith
  intro x hx
  have h₁ : P.M ≤ rank U i x - running score outside f U i - P.D := hx.2.1
  exact ht x (by linarith) hx.2.2

theorem probability (h : Inputs P N score split outside f rank dim lower top)
    (tot : Totals P N score split outside) (ok : Good P N score split outside f)
    (b : ℕ) : prob (fun x => (b:ℝ) ≤ rank top (size N) x) * ((b:ℝ)+1) ≤
      Tight.budget (constants P (Fintype.card J)) := by
  have ht := ResidualTail.tail P N score split outside f _ dim top tot ok (Data_of_inputs h) b
  simp only [ResidualTail.high,process,true_and,sum_const,nsmul_eq_mul,mul_one_div] at ht
  simpa only [prob,Fintype.expect_eq_sum_div_card,sum_boole] using ht

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.probability
