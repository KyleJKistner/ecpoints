import Bridge.ProcyclicMarginsUniform
import Bridge.ProcyclicMarginsDichotomy
import Bridge.PowerFrequencies

/-!
# Initial screen after width-one effective-count estimates

This route uses the realized unselected cost. The independent-label
product argument is developed separately.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift Selmer.Drift
variable {X : Type} {l : Filter X} {T A B L F : X → ℝ} {a b r : ℝ}
    {h : X → ℕ} {t : X → List ℚ} {U V M : X → ℝ}

theorem Narrow.cut (w : Narrow l T A B L a b) (hT : Tendsto T l atTop)
    (first : Slope l T U a) (second : Slope l T V b)
    (selected : Slope l T M (19*a/20)) (loss : Slope l T F r) (tiny : r ≤ a/100)
    (bound : ∀ᶠ x in l, (h x : ℝ) ≤ F x + (U x - M x) + 2 * V x)
    (keep : ∀ᶠ x in l, L x - F x ≤ ((t x).sum : ℝ)) :
    ∀ᶠ x in l, 5 * (h x : ℚ) ≤ 2 * (t x).sum ∧
      100 * (h x : ℚ) ≤ 44 * (t x).sum := by
  filter_upwards [full_reserve (H := fun x => (h x : ℝ)) (N := fun x => ((t x).sum : ℝ))
    hT w.pos w.small first second selected w.selected loss tiny bound keep,
    hT.eventually_gt_atTop 0] with x hx ht
  have pos := mul_pos w.pos ht
  constructor
  · have h' : 5 * (h x : ℝ) ≤ 2 * ((t x).sum : ℝ) := by
      linarith only [hx.1,pos]
    exact_mod_cast h'
  · have h' : 100 * (h x : ℝ) ≤ 44 * ((t x).sum : ℝ) := by
      linarith only [hx.2,pos]
    exact_mod_cast h'


theorem Narrow.screened (w : Narrow l T A B L a b) (hT : Tendsto T l atTop)
    (first : Slope l T U a) (second : Slope l T V b)
    (selected : Slope l T M (19*a/20)) (loss : Slope l T F r) (tiny : r ≤ a/100)
    (bound : ∀ᶠ x in l, (h x : ℝ) ≤ F x + (U x - M x) + 2 * V x)
    (keep : ∀ᶠ x in l, L x - F x ≤ ((t x).sum : ℝ)) :
    ∀ᶠ x in l, ∀ {Y : Type} (r : Y → ℕ) (good : Y → Prop) (S : Finset Y),
      Valid (t x) → Exposure r good ((t x).map lower) (h x) S → Screened r good S := by
  filter_upwards [w.cut hT first second selected loss tiny bound keep] with x hx
  exact fun {_} _ _ _ hv law => Screened.of_frequency_budget hv hx.2 law

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Narrow.cut
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Narrow.screened
