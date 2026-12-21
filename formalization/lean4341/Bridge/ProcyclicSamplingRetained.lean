import Bridge.ProcyclicSamplingRows
import Bridge.ProcyclicSamplingSparse

/-!
# Effective counts with retained data and original marked weights

The original samples can share information in every row. The transfer
bill multiplies the squared tolerance only once, even for the
simultaneous count event. An exceptional row is treated separately.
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

theorem row_exception (P : ∀ d, L d → Prop) (ok : D → Prop)
    (good : ∀ d, ok d → (counting (L d)).mass (P d) * t^2 ≤ b d) :
    oldMass f P * t^2 ≤ bill f * t^2 +
      average f (fun d => if ok d then b d else t^2) := by
  apply row_tail
  intro d
  split
  · exact good d ‹_›
  · exact mul_le_of_le_one_left (sq_nonneg t) ((counting (L d)).mass_le_one _)

variable (q : ∀ d, Triple (counting (L d)) p u (n₁ d) (n₂ d) (m d) (b d))
include q

theorem row_triple (ht : 0 ≤ t)
    (good : ∀ d g, Close p u t (n₁ d g) (n₂ d g) (m d g) → ¬ P d g) :
    oldMass f P * t^2 ≤ bill f * t^2 + average f b :=
  row_tail f P fun d => (q d).bad ht (good d)

theorem row_miss (ht : 0 ≤ t) :
    oldMass f (fun d g => ¬ Close p u t (n₁ d g) (n₂ d g) (m d g)) * t^2 ≤
      bill f * t^2 + average f b :=
  row_tail f _ fun d => (q d).miss ht


theorem row_initial (odd : 3 ≤ p) (pos : 0 ≤ u) (fixed : (c : ℚ) ≤ t)
    (nom : ∀ d, |A d - selectedTarget u| ≤ t)
    (sub : ∀ d g, m d g ≤ n₁ d g)
    (rank : ∀ d g, h d g ≤ c + (n₁ d g - m d g) + 2 * n₂ d g)
    (slack : 135*t ≤ 2*u) :
    oldMass f (fun d g => 2 * A d < 5 * (h d g : ℚ)) * t^2 ≤
      bill f * t^2 + average f b :=
  row_tail f _ fun d => (q d).initial odd pos fixed (fun _ => nom d) (sub d) (rank d) slack

theorem row_budget (odd : 3 ≤ p) (pos : 0 ≤ u) (fixed : (c : ℚ) ≤ t)
    (nom : ∀ d, |A d - selectedTarget u| ≤ t)
    (sub : ∀ d g, m d g ≤ n₁ d g)
    (rank : ∀ d g, h d g ≤ c + (n₁ d g - m d g) + 2 * n₂ d g)
    (slack : 2720*t ≤ 59*u) :
    oldMass f (fun d g => 44 * A d < 100 * (h d g : ℚ)) * t^2 ≤
      bill f * t^2 + average f b :=
  row_tail f _ fun d => (q d).budget odd pos fixed (fun _ => nom d) (sub d) (rank d) slack

omit q in
theorem row_observable
    (r : ∀ d, Risk (counting (L d)) (fun g => cost (n₁ d g) (n₂ d g)) (costTarget p u) (b d))
    (odd : 3 ≤ p) (pos : 0 ≤ u) (fixed : (c : ℚ) ≤ t)
    (nom : ∀ d, selectedTarget u - t ≤ A d)
    (rank : ∀ d g, h d g ≤ c + n₁ d g + 2 * n₂ d g)
    (slack : 30 * t ≤ u) :
    oldMass f (fun d g => 2 * A d < 5 * (h d g : ℚ)) * t^2 ≤
      bill f * t^2 + average f b :=
  row_tail f _ fun d => cost_initial (r d) odd pos fixed (fun _ => nom d) (rank d) slack

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_exception
#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_triple
#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_miss
#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_initial
#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_budget
#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_observable
