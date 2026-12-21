import Bridge.ProcyclicSamplingLimit

/-!
# Real probability upper bounds with exceptional rows

No event involving labels is tested on a discarded row. Its original
weight is charged once, even for a conjunction of desired properties.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

open ECPoints.Resample
variable {D : Type} [Fintype D] {L : D → Type} [∀ d, Fintype (L d)]
    (f : ∀ d, Fibre (L d))
    {p c : ℕ} {u t : ℚ} {n₁ n₂ m h : ∀ d, L d → ℕ}
    {A : D → ℚ} {b : D → ℚ} {P : ∀ d, L d → Prop}


def rows := ∑ d, rowMass (f d)
def rejected (ok : D → Prop) := ∑ d, if ok d then 0 else rowMass (f d)

theorem event_row_le {X : Type} [Fintype X] (w : Fibre X) (Q : X → Prop)
    (a : ℝ) (ha : 0 ≤ a) (ok : Prop) (good : ok → ((counting X).mass Q : ℝ) ≤ a) :
    (rowMass w : ℝ) * ((counting X).mass Q : ℝ) ≤
      (if ok then 0 else (rowMass w : ℝ)) + (rowMass w : ℝ) * a := by
  have hn : (0:ℝ) ≤ rowMass w := Rat.cast_nonneg.mpr (row_nonneg _)
  split
  · rename_i ho
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (good ho) hn
  · exact (mul_le_of_le_one_right hn
      (show ((counting X).mass Q : ℝ) ≤ 1 by exact_mod_cast Law.mass_le_one _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg hn ha))

theorem row_event {ok : D → Prop} {a : ℝ} (ha : 0 ≤ a)
    (good : ∀ d, ok d → ((counting (L d)).mass (P d) : ℝ) ≤ a) :
    (oldMass f P : ℝ) ≤ (bill f : ℝ) + ((rejected f ok : ℝ) + (rows f : ℝ) * a) := by
  refine (Rat.cast_le.mpr (row_cost f P)).trans ?_
  rw [Rat.cast_add]
  apply add_le_add le_rfl
  unfold average rows rejected
  push_cast
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun d _ => by
    simpa [apply_ite ((↑) : ℚ → ℝ)] using event_row_le (f d) (P d) a ha (ok d) (good d)


theorem good_event {ok : D → Prop} {a : ℝ} (ha : 0 ≤ a) (mass : rows f ≤ 1)
    (good : ∀ d, ok d → ((counting (L d)).mass (P d) : ℝ) ≤ a) :
    (oldMass f P : ℝ) ≤ (bill f : ℝ) + ((rejected f ok : ℝ) + a) :=
  (row_event f ha good).trans (add_le_add le_rfl
    (add_le_add le_rfl (mul_le_of_le_one_left ha (by exact_mod_cast mass))))

theorem old_rows :
    (∑ x, ECPoints.Resample.old f x) = rows f := by
  rw [Fintype.sum_sigma]
  rfl

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_event
#print axioms ECPoints.Curve.Sampling.Moments.Counts.good_event
#print axioms ECPoints.Curve.Sampling.Moments.Counts.old_rows
