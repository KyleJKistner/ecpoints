import Bridge.ProcyclicMarginsBounds

/-!
# Uniform reserves for both exposure budgets

A lost position may simultaneously increase the old height and
reduce the credit available from the selected set. The one-percent
loss in the full case works uniformly at p = 3.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


variable {X : Type*} {l : Filter X} {T A B M F : X → ℝ}
    {a b r : ℝ}

/-- All the limits refer to the pre-deletion counts. H and N may use
the reduced list and the actual residual rank. -/
theorem full_reserve {L H N : X → ℝ} (hT : Tendsto T l atTop)
    (pos : 0 < a) (small : b ≤ a / 8) (all : Slope l T A a)
    (wide : Slope l T B b) (selected : Slope l T M (19*a/20))
    (nominal : Slope l T L (19*a/20))
    (loss : Slope l T F r) (tiny : r ≤ a/100)
    (height : ∀ᶠ x in l, H x ≤ F x + (A x - M x) + 2 * B x)
    (retain : ∀ᶠ x in l, L x - F x ≤ N x) :
    ∀ᶠ x in l, 5 * H x + a/4 * T x < 2 * N x ∧
      100 * H x + 10*a * T x < 44 * N x := by
  have h₁ := first (c := 5) (s := a/4) (d := 2)
    hT all wide selected nominal (loss.times (7/5)) (by linarith only [pos,small,tiny])
  have h₂ := first (c := 100) (s := 10*a) (d := 44)
    hT all wide selected nominal (loss.times (36/25)) (by linarith only [pos,small,tiny])
  filter_upwards [h₁,h₂,height,retain] with x hx hy hh hn
  constructor
  · linarith only [hx,hh,hn]
  · linarith only [hy,hh,hn]

/-- The actual fixed rank, outside nominal mass and selected nominal
mass may all differ by F. The conclusion pays for the full exponential
price of every outside reassignment, including width-two places. -/
theorem wide_reserve {H R N : X → ℝ} (hT : Tendsto T l atTop)
    (pos : 0 < a) (all : Slope l T A a)
    (selected : Slope l T M (19*a/20)) (loss : Slope l T F r) (tiny : r ≤ a/24)
    (fixed : ∀ᶠ x in l, H x ≤ F x) (outside : ∀ᶠ x in l, R x ≤ A x - M x + F x)
    (retain : ∀ᶠ x in l, M x - F x ≤ N x) :
    ∀ᶠ x in l, H x + 3 * R x + a/4 * T x < 2 * N x / 3 := by
  have h := second (s := a/4) hT all selected (loss.times (14/3))
    (by linarith only [pos,tiny])
  filter_upwards [h,fixed,outside,retain] with x hx hh hr hn
  linarith only [hx,hh,hr,hn]

/-- The older proof via the realized mask is also stable under small
loss. Here R counts effective positions outside the retained block
and N counts effective positions inside. -/
theorem block_reserve {H R N : X → ℝ} (hT : Tendsto T l atTop)
    (pos : 0 < a) (all : Slope l T A a)
    (selected : Slope l T M (19*a/20)) (loss : Slope l T F r) (tiny : r ≤ a/40)
    (fixed : ∀ᶠ x in l, H x ≤ F x) (outside : ∀ᶠ x in l, R x ≤ A x - M x + F x)
    (retain : ∀ᶠ x in l, M x - F x ≤ N x) :
    ∀ᶠ x in l, 2 * (H x + 2 * R x) + a/2 * T x < N x := by
  have h := block (s := a/2) hT all selected (loss.times (7/2))
    (by linarith only [pos,tiny])
  filter_upwards [h,fixed,outside,retain] with x hx hh hr hn
  linarith only [hx,hh,hr,hn]

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.full_reserve
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.wide_reserve

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.block_reserve
