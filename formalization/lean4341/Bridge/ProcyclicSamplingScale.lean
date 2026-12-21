import Bridge.ProcyclicSamplingReal

/-!
# The simultaneous normalized event

Its complement is failure to approximate at least one of the three
entries in the effective count formula.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

def Within (p : ℕ) (T a e : ℝ) (n₁ n₂ m : ℕ) : Prop :=
  |(n₁ : ℝ)/T - a| ≤ e ∧ |(n₂ : ℝ)/T - a / ((p : ℝ)^2 - 1)| ≤ e ∧
  |(m : ℝ)/T - 19*a/20| ≤ e

structure Fits (p : ℕ) (T a e : ℝ) (u : ℚ) : Prop where
  first : |(u : ℝ)/T - a| ≤ e/2
  second : |(secondTarget p u : ℝ)/T - a / ((p : ℝ)^2 - 1)| ≤ e/2
  selected : |(selectedTarget u : ℝ)/T - 19*a/20| ≤ e/2

variable {T a e : ℝ} {p : ℕ} {u b : ℚ}

theorem normalize {x y : ℝ} (hT : 0 < T) (h : |x-y| ≤ e/2*T)
    (fit : |y/T-a| ≤ e/2) : |x/T-a| ≤ e := by
  have le : |x/T-y/T| ≤ e/2 := by
    rw [← sub_div,abs_div,abs_of_pos hT]
    exact (div_le_iff₀ hT).mpr h
  exact (abs_sub_le (x/T) (y/T) a).trans (by linarith)


theorem Triple.within (μ : Law Ω) {n₁ n₂ m : Ω → ℕ}
    (q : Triple μ p u n₁ n₂ m b) (hT : 0 < T) (he : 0 < e)
    (fit : Fits p T a e u) :
    (μ.mass (fun g => ¬ Within p T a e (n₁ g) (n₂ g) (m g)) : ℝ) *
      (e/2*T)^2 ≤ b := by
  apply q.real_bad (mul_nonneg (half_pos he).le hT.le)
  intro g h₁ h₂ hm h
  exact h ⟨normalize hT h₁ fit.first,normalize hT h₂ fit.second,normalize hT hm fit.selected⟩

open Filter
open scoped Topology

variable {X : Type*} {l : Filter X} {s : X → ℝ} {v : X → ℚ}

theorem fits_eventually (p : ℕ)
    (hu : Tendsto (fun x => (v x : ℝ) / s x) l (𝓝 a)) (he : 0 < e) :
    ∀ᶠ x in l, Fits p (s x) a e (v x) := by
  have h₂ : Tendsto (fun x => (secondTarget p (v x) : ℝ) / s x) l
      (𝓝 (a / ((p : ℝ)^2 - 1))) := by
    refine (hu.div_const ((p : ℝ)^2 - 1)).congr' (Eventually.of_forall fun x => ?_)
    simp only [secondTarget,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast]
    ring
  have h₃ : Tendsto (fun x => (selectedTarget (v x) : ℝ) / s x) l (𝓝 (19*a/20)) := by
    refine ((hu.const_mul 19).div_const 20).congr' (Eventually.of_forall fun x => ?_)
    simp only [selectedTarget,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
    ring
  filter_upwards [Metric.tendsto_nhds.mp hu (e/2) (half_pos he),
    Metric.tendsto_nhds.mp h₂ (e/2) (half_pos he),
    Metric.tendsto_nhds.mp h₃ (e/2) (half_pos he)] with x h h' h''
  rw [Real.dist_eq] at h h' h''
  exact ⟨h.le,h'.le,h''.le⟩

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.normalize
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Triple.within
#print axioms ECPoints.Curve.Sampling.Moments.Counts.fits_eventually
