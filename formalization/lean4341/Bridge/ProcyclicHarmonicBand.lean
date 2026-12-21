import Bridge.ProcyclicHarmonicEndpoints

/-!
# Full and selected central ranges

Primes exactly at a lower endpoint can be charged separately.
The common upper endpoint is included.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical


open Real OAI.NumberTheory.BSD.RADCOM

variable {u v : ℝ → ℝ} {a b d : ℝ} {w : Nat.Primes → ℝ}

theorem Endpoint.compare (hu : Endpoint u a) (hv : Endpoint v b) (lt : a < b) :
    ∀ᶠ x in atTop, u x < v x := by
  filter_upwards [hu.relative.eventually_lt hv.relative lt,
    hu.large.eventually (eventually_gt_atTop 0),hv.large.eventually (eventually_gt_atTop 0),
    scale_top.eventually (eventually_gt_atTop 0)] with X h h₁ h₂ h₃
  exact (Real.log_lt_log_iff h₁ h₂).mp ((div_lt_div_iff_of_pos_right h₃).mp h)

theorem Endpoint.mean (hu : Endpoint u a) (pos : ∀ q, 0 ≤ w q)
    (den : LogDensity w d) :
    Tendsto (fun X => primitive w (u X) / scale X) atTop (𝓝 (d*a)) := by
  refine (((harmonic_limit pos den).comp hu.large).mul hu.relative).congr' ?_
  filter_upwards [hu.large.eventually (eventually_gt_atTop 1)] with X hX
  exact div_mul_div_cancel₀ (log_pos hX).ne'

def band (u : ℝ → ℝ) (X : ℝ) := initial (upper X) \ initial (u X)

theorem mem_band {X : ℝ} {q : Nat.Primes} :
    q ∈ band u X ↔ u X < logPrime q ∧ logPrime q ≤ upper X := by
  rw [band,Finset.mem_sdiff,mem_initial,mem_initial,not_le,and_comm]


theorem central_band (hu : ∀ᶠ X in atTop, lower X ≤ u X) :
    ∀ᶠ X in atTop, ∀ q ∈ band u X, scale X ≤ (q.val : ℝ) ∧ (q.val : ℝ) ≤ X ^ (1 / scale X) := by
  filter_upwards [hu,scale_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with X h hT hx
  intro q hq
  obtain ⟨lo,hi⟩ := mem_band.mp hq
  have qp : (0:ℝ) < q.val := Nat.cast_pos.mpr q.property.pos
  refine ⟨(log_le_log_iff hT qp).mp (h.trans lo.le),?_⟩
  apply (log_le_log_iff qp (Real.rpow_pos_of_pos hx _)).mp
  rw [Real.log_rpow hx,one_div,inv_mul_eq_div]
  exact hi

theorem band_mean (hu : Endpoint u a) (lt : a < 1)
    (pos : ∀ q, 0 ≤ w q) (den : LogDensity w d) :
    Tendsto (fun X => (∑ q ∈ band u X, w q/logPrime q)/scale X)
      atTop (𝓝 ((1-a)*d)) := by
  have lim := (upper_endpoint.mean pos den).sub (hu.mean pos den)
  rw [show d*1-d*a = (1-a)*d by ring] at lim
  refine lim.congr' ?_
  filter_upwards [hu.compare upper_endpoint lt] with X hX
  rw [band,sum_sdiff_eq_sub (initial_mono hX.le),sub_div]
  rfl

theorem selected_after : ∀ᶠ X in atTop, lower X ≤ selected X :=
  (lower_endpoint.compare selected_endpoint (by norm_num)).mono (fun _ h => h.le)

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Endpoint.compare
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Endpoint.mean
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.central_band
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.band_mean
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.selected_after
