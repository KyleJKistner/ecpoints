import Bridge.ProcyclicHarmonicSteps

/-!
# From first differences to the full harmonic sum
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Real Filter Finset
open scoped Topology Classical


variable {F : ℝ → ℝ} {d e : ℝ}

theorem bounded_error (nonneg : ∀ x, 0 ≤ F x) (mono : Monotone F)
    (h : Tendsto (fun y => y * (F (y+1)-F y)) atTop (𝓝 d)) (he : 0 < e) :
    ∃ C : ℝ, ∀ᶠ y in atTop, |F y - d*log y| ≤ C + e * log y := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((step_error h he).and (eventually_ge_atTop 1))
  let C := F (N+1) + |d| * log (N+1)
  have base (y : ℝ) (hy : N ≤ y) (hlo : y ≤ N+1) :
      |F y - d*log y| ≤ C + e * log y := by
    have hh := (hN y hy).2
    have pos := log_nonneg hh
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (nonneg y),abs_mul,abs_of_nonneg pos]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg he.le pos))
    exact add_le_add (mono hlo) (mul_le_mul_of_nonneg_left
      (log_le_log (lt_of_lt_of_le zero_lt_one hh) hlo) (abs_nonneg d))


  have steps (n : ℕ) (y : ℝ) (hy : N ≤ y) (hu : y ≤ N+n+1) :
      |F y - d*log y| ≤ C + e * log y := by
    induction n generalizing y with
    | zero =>
      rw [Nat.cast_zero,add_zero] at hu
      exact base y hy hu
    | succ n ih =>
      rw [Nat.cast_succ] at hu
      by_cases lo : y ≤ N+1
      · exact base y hy lo
      have hv : N ≤ y-1 := by linarith only [lo]
      have hn := ih (y-1) hv (by linarith only [hu])
      have hi := (hN (y-1) hv).1
      rw [sub_add_cancel] at hi
      have heq : F y - d*log y =
          F y - F (y-1) - d*(log y - log (y-1)) + (F (y-1)-d*log (y-1)) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by linarith only [hi,hn])
  refine ⟨C,eventually_atTop.2 ⟨N, fun y hy => ?_⟩⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (y-N)
  exact steps n y hy (by linarith only [hn])

theorem logarithmic_limit (nonneg : ∀ x, 0 ≤ F x) (mono : Monotone F)
    (h : Tendsto (fun y => y * (F (y+1)-F y)) atTop (𝓝 d)) :
    Tendsto (fun y => F y / log y) atTop (𝓝 d) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,hC⟩ := bounded_error nonneg mono h (half_pos he)
  filter_upwards [hC,Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    (Real.tendsto_log_atTop.const_div_atTop C).eventually (gt_mem_nhds (half_pos he))]
    with y hc pos small
  have le := (div_lt_iff₀ pos).mp small
  rw [Real.dist_eq,div_sub' pos.ne',mul_comm _ d,abs_div,abs_of_pos pos,div_lt_iff₀ pos]
  linarith only [hc,le]

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.bounded_error
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.logarithmic_limit
