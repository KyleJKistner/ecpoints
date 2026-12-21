import Bridge.CurveDescent

/-!
# A uniform lower bound for the exceptional-zero gap over the rationals

Only the quadratic subfields need to descend. No hypothesis that a
relative Galois group has no quadratic quotient is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open Module

namespace ClassCount

variable (exceptional : IntermediateField ℚ QB → Prop)
  (β : IntermediateField ℚ QB → ℝ)

/-- One upper threshold for every member of a finite list of ambient fields. -/
theorem fixed_gap (M : ℕ → IntermediateField ℚ QB)
    (fin : ∀ n, NumberField (M n)) (gal : ∀ n, IsGalois ℚ (M n)) (g : ℕ)
    (lt : ∀ J, exceptional J → β J < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ n < g,
    ∀ L : IntermediateField ℚ QB,
      (∀ J : IntermediateField ℚ QB, J ≤ L → finrank ℚ J = 2 → J ≤ M n) →
      ∀ J : IntermediateField ℚ QB, J ≤ L → finrank ℚ J = 2 → exceptional J →
        1 / (40 * Real.sqrt (Real.log t)) ≤ 1 - β J := by
  have gap : Tendsto (fun t : ℝ => 1 / (40 * Real.sqrt (Real.log t))) atTop (𝓝 0) :=
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 40)).const_div_atTop 1
  apply (eventually_all_finite (Set.finite_Iio g)).mpr
  intro n _
  let _ := fin n
  let _ := gal n
  have h : ∀ᶠ t : ℝ in atTop, ∀ J ∈ Set.Iic (M n), exceptional J →
      1 / (40 * Real.sqrt (Real.log t)) ≤ 1 - β J := by
    apply (eventually_all_finite (ECPoints.Curve.Record.finite_below _)).mpr
    intro J _
    by_cases e : exceptional J
    · exact (gap.eventually_lt_const (sub_pos.mpr (lt J e))).mono fun _ hv _ => hv.le
    · exact Eventually.of_forall fun _ he => (e he).elim
  filter_upwards [h] with _ hh
  exact fun _ descend J hJ deg => hh J (descend J hJ deg)

end ClassCount
end ECPoints.Curve.Sampling.Moments.Counts.Harmonic
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.ClassCount.fixed_gap
