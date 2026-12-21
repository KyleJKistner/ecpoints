import Bridge.ProcyclicSamplingRows
import Bridge.ProcyclicSamplingReadings
import Bridge.ProcyclicSamplingPredictions

/-!
# The count inputs on actual complete label vectors

Every relabeling of a uniform label vector is allowed. In particular
coordinate translations can be chosen separately for each retained
history.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

variable (p : Nat.Primes) (a : ℕ) (U : Finset Nat.Primes)
    (σ : Ω ≃ Reading p a U) (j : U → ℕ) (hj : ∀ i, j i ≤ a)

theorem labels_uniform (Q : Reading p a U → Prop) :
    (counting Ω).mass (fun g => Q (σ g)) =
      ((Nat.card {v // Q v} : ℚ) / ((p.val ^ a)^U.card : ℕ)) * total (counting Ω) := by
  let : Nonempty Ω := ⟨σ.symm 1⟩
  have h : Nat.card {g // Q (σ g)} = Nat.card {v // Q v} :=
    Nat.card_congr (Equiv.subtypeEquiv σ fun _ => Iff.rfl)
  rw [counting_mass,counting_total,mul_one,h,← Nat.card_eq_fintype_card,
    Nat.card_congr σ,reading_card]

include hj
theorem labels_tests (I : Finset U) :
    Marginals (counting Ω) I (succeeds p a U σ j) (trialRate p a U j) ∧
    Pairwise (counting Ω) I (succeeds p a U σ j) (trialRate p a U j) :=
  readings_tests _ p a U σ (labels_uniform p a U σ) j hj I

theorem label_score (I : Finset U) (w : U → ℚ) {u e : ℚ}
    (bias : |center I w (trialRate p a U j) - u| ≤ e) :
    Risk (counting Ω) (score I (succeeds p a U σ j) w) u
      (spread I w (trialRate p a U j) + e^2) := by
  let : Nonempty Ω := ⟨σ.symm 1⟩
  obtain ⟨h₁,h₂⟩ := labels_tests p a U σ j hj I
  simpa only [counting_total,mul_one] using score_test h₁ h₂ bias


theorem label_count (I : Finset U) {u e : ℚ}
    (bias : |(∑ i ∈ I, trialRate p a U j i) - u| ≤ e) :
    Risk (counting Ω) (fun g => successes I (succeeds p a U σ j) g) u (widthBill I e) := by
  let : Nonempty Ω := ⟨σ.symm 1⟩
  obtain ⟨h₁,h₂⟩ := labels_tests p a U σ j hj I
  simpa only [counting_total,mul_one] using count_test h₁ h₂ bias

theorem labels_triple (I J K : Finset U) {u e : ℚ}
    (bias : Predictions p.val u e I J K (trialRate p a U j)) :
    Triple (counting Ω) p.val u (successes I (succeeds p a U σ j))
      (successes J (succeeds p a U σ j)) (successes K (succeeds p a U σ j))
      (threeBill I J K e) := by
  let : Nonempty Ω := ⟨σ.symm 1⟩
  simpa only [counting_total,mul_one] using bias.triple
    (labels_tests p a U σ j hj I) (labels_tests p a U σ j hj J) (labels_tests p a U σ j hj K)

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.labels_uniform
#print axioms ECPoints.Curve.Sampling.Moments.Counts.labels_tests
#print axioms ECPoints.Curve.Sampling.Moments.Counts.label_score
#print axioms ECPoints.Curve.Sampling.Moments.Counts.label_count
#print axioms ECPoints.Curve.Sampling.Moments.Counts.labels_triple
