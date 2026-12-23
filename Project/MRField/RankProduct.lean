import MRField.OrderedSlots

/-! # A uniform tail bound from resampling estimates in the actual positions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Sampling.Uniform
open Finset Function MRChecks MRChecks.Quotas MRChecks.Histories MRChecks.Balance
open scoped Classical BigOperators
variable {I H J : Type} [Fintype I] [Fintype J] [DecidableEq J] (c : I → J)
  (P : Bounds) (score : H → J → ℝ) (split : J → ℝ) (outside : H → ℝ)
variable [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
  (r : H → Finset I → (∀ i, X i) → ℝ)
  (dim : H → ℕ) (lower : H → Finset H) (top : H)

structure RankTests : Prop where
  totals : Totals P (amounts c) score split outside
  depth : dim top < P.depth
  less : ∀ U, ∀ V ∈ lower U, dim V < dim U
  limit : ∀ U, (lower U).card ≤ P.branches
  start : ∀ U x, r U ∅ x ≤ P.R * Fintype.card I + P.D
  inc : ∀ U s j, j ∉ s → ∀ x, r U (insert j s) x ≤ r U s x + P.D
  prior : ∀ U s j, j ∉ s → ∀ x y, r U s (update x j y) = r U s x
  single : ∀ U s j, j ∉ s → ∀ x,
    P.M + (outside U + ∑ t ∈ s, score U (c t)) + P.D ≤ r U s x →
    (∀ V ∈ lower U, P.M + r V s x ≤ r U s x) →
    prob (fun y : X j => ¬ r U (insert j s) (update x j y) ≤
      r U s x + net score split U (c j)) ≤ tolerance P

variable {c P score split outside r dim lower top}

theorem RankTests.bound [Nonempty J] (h : RankTests c P score split outside r dim lower top)
    (b : ℕ) : prob (fun x => (b:ℝ) ≤ r top univ x) * ((b:ℝ)+1) ≤
      Tight.budget (constants P (Fintype.card J)) := by
  obtain ⟨f,t,good,he⟩ := order_slots c P score split outside h.totals
  let rank := fun U i => r U (taken t i)
  have hi : Inputs P (amounts c) score split outside f rank dim lower top := by
    refine ⟨h.depth,h.less,h.limit,?_,?_,?_⟩
    · intro U x
      unfold rank
      rw [none_taken,amount_size]
      exact h.start U x
    · intro U i hi x
      unfold rank
      rw [insert_next t hi]
      exact h.inc _ _ _ (missing t hi) _
    intro U i hi
    refine ⟨_,h.prior U _ _ (missing t hi),fun x hx hl => ?_⟩
    have hc := h.single U _ _ (missing t hi) x
    rw [sum_taken c t he _ hi.le,he] at hc
    unfold rank
    rw [insert_next t hi]
    exact hc hx hl
  have hb := probability hi h.totals good b
  unfold rank at hb
  rwa [all_taken] at hb

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.RankTests.bound
