import Bridge.ProcyclicMarginsDichotomy

/-!
# Uniform width-one margin for the direct product

At p = 3 the saving before losses is 55/243 × 19/20 minus
1/40 + 5/32. A one-percent simultaneous loss on four quantities
still permits an exponential reserve of 1/128.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open Margin
variable {X : Type} {l : Filter X} {T A B L F : X → ℝ} {a b r : ℝ}

theorem reserve {H U V N : X → ℝ}
    (w : Margin.Narrow l T A B L a b) (hT : Tendsto T l atTop)
    (loss : Slope l T F r) (tiny : r ≤ a/100)
    (height : ∀ᶠ x in l, H x ≤ F x)
    (one : ∀ᶠ x in l, U x ≤ A x - L x + F x)
    (two : ∀ᶠ x in l, V x ≤ B x + F x)
    (retain : ∀ᶠ x in l, L x - F x ≤ N x) :
    ∀ᶠ x in l, H x / 2 + U x / 2 + 5 * V x / 4 + a / 128 * T x <
      55 / 243 * N x := by
  have left := ((((w.first.sub w.selected).times (1/2)).add (w.second.times (5/4))).add
    (loss.times (9/4 + 55/243))).add (Slope.linear hT (a/128))
  have h := left.compare (w.selected.times (55/243)) hT
    (by linarith only [w.pos,w.small,tiny])
  filter_upwards [h,height,one,two,retain] with x hx hh hu hv hn
  linarith only [hx,hh,hu,hv,hn]

theorem worst_gap (a : ℝ) (ha : 0 < a) :
    a / 40 + (5/4) * (a/8) + (9/4 + 55/243) * (a/100) + a/128 <
      (55 / 243)*(19*a/20) := by linarith only [ha]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.reserve
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.worst_gap
