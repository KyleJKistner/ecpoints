import Bridge.ProcyclicMarginsUniform

/-!
# Arbitrary deletion and perturbation costs of order o(T)
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


variable {X : Type*} {l : Filter X} {T A B F : X → ℝ} {a : ℝ}

theorem Slope.perturb (h : Slope l T A a) (ht : Tendsto T l atTop)
    (cost : Slope l T F 0) (δ : ∀ᶠ x in l, |B x - A x| ≤ F x) :
    Slope l T B a := by
  have lo : Slope l T (fun x => A x - F x) a := by simpa using h.sub cost
  have hi : Slope l T (fun x => A x + F x) a := by simpa using h.add cost
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [ht.eventually_gt_atTop 0,δ] with x hx hd
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hd).1]) hx.le
  · filter_upwards [ht.eventually_gt_atTop 0,δ] with x hx hd
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hd).2]) hx.le

theorem Slope.trim (h : Slope l T A a) (ht : Tendsto T l atTop)
    (cost : Slope l T F 0) (δ : ∀ᶠ x in l, A x - F x ≤ B x ∧ B x ≤ A x) :
    Slope l T B a := by
  refine h.perturb ht cost ?_
  filter_upwards [δ] with x hx
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
  linarith only [hx.1]

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Slope.perturb
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Slope.trim
