import Bridge.ProcyclicMarginsSlope
import Mathlib.Tactic.Linarith

/-!
# Strict margins for truncated sets of positions

All losses are computed on the same sample. They may depend on the
observed data. The hypotheses do not require independent losses.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


variable {X : Type*} {l : Filter X} {T A B M F : X → ℝ}
    {a b u r : ℝ}

/-- For a width-one exposure, A and M count all and selected effective
positions. B counts all effective width-two positions. F is the base
height plus any lost positions charged at their full cost.
The nominal selected count L is a lower bound before effectiveness. -/
theorem first {L : X → ℝ} (hT : Tendsto T l atTop)
    (all : Slope l T A a) (second : Slope l T B b) (selected : Slope l T M u)
    (nominal : Slope l T L u) (loss : Slope l T F r)
    {c d s : ℝ} (gap : c * (r + (a-u) + 2*b) + s < d*u) :
    ∀ᶠ x in l, c * (F x + (A x - M x) + 2 * B x) + s * T x < d * L x :=
  ((((loss.add (all.sub selected)).add (second.times 2)).times c).add
    (Slope.linear hT s)).compare (nominal.times d) hT gap

/-- In a width-two exposure, A and M now count the total and selected
nominal success masses. The coefficient three is the largest possible
outside price, obtained at width two. -/
theorem second {s : ℝ} (hT : Tendsto T l atTop)
    (all : Slope l T A a) (selected : Slope l T M u) (loss : Slope l T F r)
    (gap : r + 3 * (a - u) + s < 2*u/3) :
    ∀ᶠ x in l, F x + 3 * (A x - M x) + s * T x < 2 * M x / 3 := by
  have h := ((loss.add ((all.sub selected).times 3)).add (Slope.linear hT s)).compare
    (selected.times (2/3)) hT (by linarith only [gap])
  filter_upwards [h] with x hx
  linarith only [hx]

/-- The effective width-two estimate also has a strict margin. -/
theorem block {s : ℝ} (hT : Tendsto T l atTop)
    (all : Slope l T A a) (selected : Slope l T M u) (loss : Slope l T F r)
    (gap : 2*(r + 2 * (a-u)) + s < u) :
    ∀ᶠ x in l, 2 * (F x + 2 * (A x - M x)) + s * T x < M x :=
  (((loss.add ((all.sub selected).times 2)).times 2).add (Slope.linear hT s)).compare
    selected hT gap

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.first
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.second
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.block
