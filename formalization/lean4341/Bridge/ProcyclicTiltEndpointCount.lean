import Bridge.ProcyclicTiltEndpointRatio
import Bridge.PowerCounts

/-!
# Cumulative interval estimates imply the actual rational frequency bound
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval
open Filter Finset
open scoped Topology Classical


open ECPoints.Conductor
open ECPoints.Drift

/-- A common positive scale may absorb generator multiplicity, the choice
of a cyclotomic basis or the logarithm used for ordinary prime counts.
Only the differences of the cumulative functions N,F are prescribed. -/
def Estimates {Ω : Type} (X H J P D c M γ : ℝ) (n k : ℕ)
    (s : Finset Ω) (r : Ω → Prop) (u : ℚ) : Prop :=
  ∃ (τ B : ℝ) (μ N F : ℝ → ℝ), 0 < τ ∧ 1 ≤ D * P^(k*n) * B ∧
    γ * (J-H) / Real.log X ≤ μ J - μ H ∧
    N J - N H = τ * s.card ∧ F J - F H = τ * (s.filter r).card ∧
    (∀ t ∈ ({H,J} : Finset ℝ), |N t - μ t * B| ≤ M * endpointLoss c X t) ∧
    (∀ t ∈ ({H,J} : Finset ℝ), |F t - μ t * ((u:ℝ)*B)| ≤ M * endpointLoss c X t)

variable {D P c M γ : ℝ} {ε : ℚ}
local notation "η₀" => (1/20 : ℝ)

theorem accurate (hD : 0 < D) (hp : 1 ≤ P) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hM : 0 ≤ M) (hγ : 0 < γ) (hε : 0 < ε) (C : ℝ) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (H J : ℝ) (n : ℕ)
      (Ω : Type) (s : Finset Ω) (r : Ω → Prop) (u : ℚ),
      Real.exp ((Real.log X)^η₀) ≤ H → J = (1+(Real.log X)⁻¹ ^ 2) * H →
      (n:ℝ) ≤ (Real.log (Real.log X))^2 + C → 0 ≤ u → u ≤ 1 →
      Estimates X H J P D c M γ n k s r u → |rate s r - u| ≤ ε := by
  filter_upwards [normalize hc hc' hM hγ,
    ratio hD hp (half_pos hc) ε (by exact_mod_cast hε) C (3*(3*M)/γ) k] with X norm div
  intro H J n Ω s r u low step count hu hu' data
  obtain ⟨τ,B,μ,N,F,pos,bound,growth,numer,denom,eN,eF⟩ := data
  obtain ⟨hμ,hF⟩ := norm H J μ F ((u:ℝ)*B) low step growth eF
  have hN := (norm H J μ N B low step growth eN).2
  have hP : 0 < P := zero_lt_one.trans_le hp
  have bp : 0 < B := pos_of_mul_pos_right (zero_lt_one.trans_le bound) (by positivity)
  have bb : 1 ≤ D * vectorBudget P C k X * B :=
    bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (support_le_vectorBudget hp count) hD.le) bp.le)
  have err := (div _ _ u B (by exact_mod_cast hu) (by exact_mod_cast hu') hF hN bb).2
  rw [numer,denom,div_div_div_cancel_right₀ hμ.ne',mul_div_mul_left _ _ pos.ne'] at err
  unfold rate mass
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  exact err.le

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.Estimates
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.accurate
