import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Normalized counts under simultaneous limits

The filter may be the marked probability filter, the filter of rows
after a resampling, or a deterministic family of conditional laws.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


variable {X C : Type*} {l : Filter X} {T f g : X → ℝ} {a b : ℝ}

def Slope (l : Filter X) (T f : X → ℝ) (a : ℝ) :=
  Tendsto (fun x => f x / T x) l (𝓝 a)

namespace Slope

theorem add (hf : Slope l T f a) (hg : Slope l T g b) :
    Slope l T (fun x => f x + g x) (a+b) := by
  simpa only [Slope,add_div] using Tendsto.add hf hg

theorem sub (hf : Slope l T f a) (hg : Slope l T g b) :
    Slope l T (fun x => f x - g x) (a-b) := by
  simpa only [Slope,sub_div] using Tendsto.sub hf hg

theorem times (hf : Slope l T f a) (b : ℝ) :
    Slope l T (fun x => b * f x) (b*a) := by
  simpa only [Slope,mul_div_assoc] using Tendsto.const_mul b hf

theorem fixed (hT : Tendsto T l atTop) (c : ℝ) :
    Slope l T (fun _ => c) 0 := tendsto_const_nhds.div_atTop hT

theorem linear (hT : Tendsto T l atTop) (a : ℝ) :
    Slope l T (fun x => a * T x) a := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hT.eventually_gt_atTop 0] with x hx
  exact (mul_div_cancel_right₀ a hx.ne').symm

theorem compare (hf : Slope l T f a) (hg : Slope l T g b)
    (hT : Tendsto T l atTop) (lt : a < b) :
    ∀ᶠ x in l, f x < g x := by
  filter_upwards [Tendsto.eventually_lt hf hg lt,hT.eventually_gt_atTop 0] with x h hx
  exact (div_lt_div_iff_of_pos_right hx).mp h

theorem persist (hf : Slope l T f a) (hg : Slope l T g 0)
    (hT : Tendsto T l atTop) (pos : 0 < a) :
    ∀ᶠ x in l, a/2 * T x + g x < f x :=
  ((linear hT _).add hg).compare hf hT (by simpa only [add_zero] using half_lt_self pos)

theorem grouped (A : Finset C) (w : C → ℝ) {n : C → X → ℝ}
    (h : ∀ c ∈ A, Slope l T (n c) a) :
    Slope l T (fun x => ∑ c ∈ A, w c * n c x) (a * ∑ c ∈ A, w c) := by
  unfold Slope
  simp_rw [div_eq_mul_inv,sum_mul,mul_sum]
  apply tendsto_finsetSum
  intro c hc
  rw [mul_comm a]
  exact (h c hc).times (w c)

end Slope

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Slope.add
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Slope.sub
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Slope.times
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Slope.fixed
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Slope.linear
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Slope.compare
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Slope.persist
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Slope.grouped
