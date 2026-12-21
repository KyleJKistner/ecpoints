import Bridge.ProcyclicTiltUpper

/-!
# Clipped transfer of conditional rank tails

Each exposure takes place on the original conditional law. A label
model is used only to integrate the clipped upper bound. The costs
of errors and missing records are paid without any exponential factor.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift ECPoints.Resample Selmer.Drift
variable {D B : Type} [Fintype D] [Fintype B] {L : D → Type}
  [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)]
  (r : ∀ d, Fibre (L d)) (b : D → ℚ) {e : Before r → B} {ν : B → ℚ}
  (keep : Fits (old r) e ν) (R : B → Prop)
  {Ω : B → Type} (rank : ∀ y, Ω y → ℕ) (good : ∀ y, Ω y → Prop)
  (S : ∀ y, Finset (Ω y)) (t : D → List ℚ) (m : ∀ d, L d → ℚ)
  (pay : ∀ d, Budget (t d) (m d)) (pos : ∀ d, 0 ≤ b d)
  (history : ∀ x : Before r, ¬ R (e x) → ∃ h : ℕ,
    Exposure (rank (e x)) (good (e x)) ((t x.1).map lower) h (S (e x)) ∧
    base^h ≤ m x.1 ((r x.1).read x.2))

include keep pay pos history in
theorem screened (n : ℕ) :
    (∑ y, ν y * rate (S y) (high (rank y) (good y) n)) ≤
      (∑ d, b d) * (8 / base^n) + Selmer.Support.mass ν R +
      ((∑ y, ν y) - ∑ x, old r x) + ECPoints.Resample.bill r b := by
  refine (outside_bounded r b keep
    (fun y => rate (S y) (high (rank y) (good y) n)) R
    (fun d z => cap (t d) n (m d z)) ?_ (fun _ => rate_bounds _ _)
    (fun d z => interval_cap (pay d).valid ((pay d).nonneg z) n)).trans ?_
  · intro x hx
    obtain ⟨_,law,hc⟩ := history x hx
    exact exposure_cap (pay x.1).valid law hc n
  · have h := sum_le_sum (s := univ) fun d _ => (pay d).mean (pos d) n
    rw [sum_mul]
    linarith only [h]

include keep pay pos history in
theorem unconditional (hn : ∀ y, 0 ≤ ν y) (n : ℕ) :
    (∑ y, ν y * rate (S y) (fun z => n ≤ rank y z)) ≤
      (∑ d, b d) * (8 / base^n) + Selmer.Support.mass ν R +
      ((∑ y, ν y) - ∑ x, old r x) + ECPoints.Resample.bill r b +
      ∑ y, ν y * rate (S y) (fun z => ¬ good y z) := by
  have h := screened r b keep R rank good S t m pay pos history n
  refine le_trans ?_ (add_le_add_left h _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (rate_cut _ _ _) (hn y)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.screened
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.unconditional
