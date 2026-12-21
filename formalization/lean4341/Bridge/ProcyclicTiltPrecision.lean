import Bridge.ProcyclicTiltSchedule
import Bridge.PowerFrequencies

/-!
# A single absolute precision pays every active projected order

The two estimates concern original probabilities. No additional
conditional law under survival is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

open ECPoints.Drift Selmer.Drift
variable {D : Subgroup G} (hd : D ∈ Margin.active π)
local notation "μ₀" => probability p d π D

def precision : ℚ := 1 / (p.val : ℚ)^d / 81

theorem precision_pos : 0 < precision p d := by
  have : 0 < (p.val : ℚ) := Nat.cast_pos.mpr p.property.pos
  unfold precision
  positivity

include hd in
theorem precision_le : precision p d ≤ (μ₀) / 81 :=
  div_le_div_of_nonneg_right (minimum p d π hd) (by norm_num)

variable {Ω : Type*} (u down z : Finset Ω) (dis : Disjoint u down)
    (rest : Disjoint (u.disjUnion down dis) z)
    {r : Ω → ℕ} {good : Ω → Prop} {t : List ℚ} {h : ℕ}

include hd in
/-- A single tolerance independent of the inertia type suffices. -/
theorem expose (odd : 3 ≤ p.val)
    (activity : |share (u.disjUnion down dis) z - (μ₀)| ≤ precision p d)
    (both : 2 ≤ h → mass u / (mass u + mass down + mass z) ≤
      (μ₀) / (p.val : ℚ)^2 + precision p d)
    (up : Exposure r good t (h+1) u) (dn : Exposure r good t (h-1) down)
    (stay : Exposure r good t h z) :
    Exposure r good (lower (μ₀) :: t) h ((u.disjUnion down dis).disjUnion z rest) := by
  have pos := (valid_probability p d π D).1
  have le := precision_le p d π hd
  refine Exposure.of_frequencies u down z dis rest (μ₀) pos (activity.trans le)
    (fun hh => (both hh).trans (add_le_add ?_ le)) up dn stay
  refine div_le_div_of_nonneg_left pos.le (by norm_num) ?_
  have ho : (3:ℚ) ≤ p.val := by exact_mod_cast odd
  nlinarith only [ho]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.precision_pos
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.precision_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.expose
