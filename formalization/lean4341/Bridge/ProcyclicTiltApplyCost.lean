import Bridge.ProcyclicTiltApplyDeletion
import Bridge.PowerReplacementSparseIdealScale

/-!
# Uniform logarithmic allowance after both deletions
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
open ECPoints.Exclusion ECPoints.PowerLocal.Conditioning
open ECPoints.Curve.Record (Cycle UnramClass classes)
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


/-- One numerical estimate, independent of the prior or the mode. -/
def Affordable (S : PrimeSet) (b : ℕ) (c M X : ℝ) (err : ℝ → ℝ) : Prop :=
  1 ≤ Real.log X ∧ ∀ t ≥ Selected.lower X, 0 ≤ err t ∧
    TrialBudget.charge S * Real.log X * b +
      (b+b : ℝ) * (err t + TrialBudget.charge S * Real.log X) ≤ M * Thin.allowance c X t

theorem cost (S : PrimeSet) (b : ℕ) (c : ℝ) (hc : 0 < c) (D : ℝ) (hD : 0 ≤ D) :
    ∃ c' M : ℝ, 0 < c' ∧ c' ≤ 1/2 ∧ 0 ≤ M ∧
      ∀ᶠ X : ℝ in atTop, Affordable S b c' M X
        (fun t => D * (t * Real.exp (-c * Real.sqrt (Real.log t)))) := by
  let c' := min (c/2) (1/2)
  have hbc : c' < c := (min_le_left _ _).trans_lt (half_lt_self hc)
  have hp := TrialBudget.charge_pos S
  refine ⟨c',TrialBudget.charge S * b + (b+b : ℝ) * (D + TrialBudget.charge S),
    lt_min (half_pos hc) (by norm_num),min_le_right _ _,by positivity,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Sparse.ideal_corrections c,Sparse.allowance_bound 1 0 hbc] with X hx reduce upper
  refine ⟨hx,?_⟩
  intro t ht
  have h := upper t ht
  simp only [Nat.cast_zero,Nat.cast_one,one_mul,add_zero] at h
  have hl := mul_le_mul_of_nonneg_left
    ((reduce t ht).1.trans ((reduce t ht).2.trans h)) hp
  have tpos : 0 < t := (Real.exp_pos _).trans_le ht
  refine ⟨by positivity,?_⟩
  rw [add_mul (TrialBudget.charge S * b) _ (Thin.allowance c' X t),
    mul_right_comm (TrialBudget.charge S) (b : ℝ),mul_assoc (b+b : ℝ) (D + TrialBudget.charge S),
    add_mul D (TrialBudget.charge S)]
  exact add_le_add (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h hD) hl) (by positivity))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.Affordable
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.cost
