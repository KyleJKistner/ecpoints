import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Bridge.ProcyclicHarmonicWindows

/-!
# The moving logarithmic prime endpoints

The upper endpoint is log X divided by T, and the two lower
endpoints are log T and (log X)^(1/20). Endpoint conventions
are recorded by a half-open interval.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical


open Real OAI.NumberTheory.BSD.RADCOM

def scale (X : ℝ) := Real.log (Real.log X)

theorem scale_top : Tendsto scale atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

def lower (X : ℝ) := log (scale X)
def selected (X : ℝ) := (log X) ^ ((1:ℝ)/20)
def upper (X : ℝ) := log X / scale X

structure Endpoint (y : ℝ → ℝ) (d : ℝ) : Prop where
  large : Tendsto y atTop atTop
  relative : Tendsto (fun X => log (y X) / scale X) atTop (𝓝 d)

theorem log_scale : Tendsto (fun X => log (scale X) / scale X) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp scale_top

theorem lower_endpoint : Endpoint lower 0 := by
  have h : Tendsto lower atTop atTop := Real.tendsto_log_atTop.comp scale_top
  refine ⟨h,?_⟩
  have g : Tendsto (fun X => log (lower X) / lower X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
  have q := g.mul log_scale
  rw [mul_zero] at q
  refine q.congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop (0:ℝ))] with X hX
  exact div_mul_div_cancel₀ hX.ne'


theorem selected_endpoint : Endpoint selected (1/20) := by
  refine ⟨(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp Real.tendsto_log_atTop,?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    scale_top.eventually (eventually_gt_atTop (0:ℝ))] with X hx ht
  rw [selected,Real.log_rpow hx]
  exact (mul_div_cancel_right₀ _ ht.ne').symm

theorem upper_relative : Tendsto (fun X => log (upper X) / scale X) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub log_scale
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    scale_top.eventually (eventually_gt_atTop (0:ℝ))] with X hx ht
  rw [upper,log_div hx.ne' ht.ne',sub_div]
  change 1 - _ = scale X / scale X - _
  rw [div_self ht.ne']

theorem upper_endpoint : Endpoint upper 1 := by
  refine ⟨?_,upper_relative⟩
  have tend := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    Real.tendsto_log_atTop)
  refine tendsto_atTop.2 fun r => ?_
  let s := max r 1
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [tend.eventually (gt_mem_nhds (one_div_pos.mpr hs)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    scale_top.eventually (eventually_gt_atTop (0:ℝ))] with X h hx ht
  change scale X / log X < 1/s at h
  apply (le_max_left r 1).trans
  rw [upper,le_div_iff₀ ht]
  rw [div_lt_div_iff₀ hx hs] at h
  linarith only [h]


end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.lower_endpoint
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.selected_endpoint
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.upper_endpoint
