import Bridge.ProcyclicTiltSiteTV
import Bridge.ProcyclicTiltSiteGlue
import Bridge.ProcyclicTiltCombined

/-!
# The clipped conditional rank moment on a larger vector of labelled sites
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift ECPoints.PowerLocal.Conditioning

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
    (W : Row B) (n : ℕ)

def capped (v : B) : ℝ := cap W.t n (W.cost v)

omit [Fintype B] in
theorem capped_bounds (v : B) : 0 ≤ capped W n v ∧ capped W n v ≤ 1 := by
  have hn : 0 ≤ W.cost v := pow_nonneg positive.le _
  unfold capped
  exact_mod_cast interval_cap W.valid hn n

theorem capped_sum (pay : W.load ≤ W.credit) :
    ∑ v, capped W n v ≤ Fintype.card B * (8 / (3/2)^n) := by
  have h := (Rat.cast_le (K := ℝ)).mpr ((W.budget pay).sum n)
  unfold base at h
  simpa only [capped,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_natCast] using h

theorem capped_tv [Nonempty X] [Nonempty A] (pay : W.load ≤ W.credit) (j : Projection A B)
    (r : X → A) {ε : ℝ}
    (dist : (∑ y, |prob (fun x => r x = y) - 1/(Fintype.card A:ℝ)|) / 2 ≤ ε) :
    ∑ x, capped W n (j.read (r x)) ≤ Fintype.card X * (8 / (3/2)^n + ε) :=
  tv r (fun y => capped W n (j.read y)) (fun _ => capped_bounds W n _)
    (project j _ (capped_sum W n pay)) dist

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.capped_bounds
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.capped_sum
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.capped_tv
