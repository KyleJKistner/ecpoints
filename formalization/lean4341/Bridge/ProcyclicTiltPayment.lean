import Bridge.ProcyclicTiltRow
import Bridge.ProcyclicTiltReserve

/-!
# The width-one schedule pays for the original conditional rank tail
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
    {Z : X → Type} (W : ∀ x, Row (Z x))

theorem load_margin (H : Margin.Narrow l T A B L a b) (hT : Tendsto T l atTop)
    (loss : Slope l T F r) (tiny : r ≤ a/100)
    (fixed : ∀ᶠ x in l, ((W x).fixed : ℝ) ≤ F x)
    (one : ∀ᶠ x in l, (W x).amount 1 ≤ A x - L x + F x)
    (two : ∀ᶠ x in l, (W x).amount 2 ≤ B x + F x)
    (kept : ∀ᶠ x in l, L x - F x ≤ ((W x).t.sum : ℝ)) :
    ∀ᶠ x in l, (W x).load + a/128 * T x < (W x).credit :=
  reserve (H := fun x => ((W x).fixed : ℝ))
    (U := fun x => (W x).amount 1) (V := fun x => (W x).amount 2)
    (N := fun x => ((W x).t.sum : ℝ)) H hT loss tiny fixed one two kept

theorem payment [∀ x, Fintype (Z x)] (H : Margin.Narrow l T A B L a b) (hT : Tendsto T l atTop)
    (loss : Slope l T F r) (tiny : r ≤ a/100)
    (fixed : ∀ᶠ x in l, ((W x).fixed : ℝ) ≤ F x)
    (one : ∀ᶠ x in l, (W x).amount 1 ≤ A x - L x + F x)
    (two : ∀ᶠ x in l, (W x).amount 2 ≤ B x + F x)
    (kept : ∀ᶠ x in l, L x - F x ≤ ((W x).t.sum : ℝ)) :
    ∀ᶠ x in l, ((W x).factor : ℝ) < Real.exp (-(a/128 * T x)) ∧
      Budget (W x).t (W x).cost := by
  filter_upwards [load_margin W H hT loss tiny fixed one two kept,
    hT.eventually_gt_atTop 0] with x hx ht
  constructor
  · apply lt_of_le_of_lt (W x).factor_le
    rw [Real.exp_lt_exp]
    linarith only [hx]
  · apply (W x).budget
    linarith only [hx,mul_pos H.pos ht]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.load_margin
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.payment
