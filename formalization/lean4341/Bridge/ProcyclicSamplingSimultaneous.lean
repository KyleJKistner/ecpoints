import Bridge.ProcyclicSamplingAggregate

/-!
# Simultaneous windows for statistics on the same sample

The estimates apply when candidate sets overlap, including when one
is contained in another. A discarded event is charged only once.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments
open Selmer.Trials Finset
open scoped Classical

variable {Ω ι : Type*} [Fintype Ω] (μ : Law Ω)


variable {X Y Z : Ω → ℚ} {u v w x y z t : ℚ} {μ}
    {A B D : Ω → Prop}

theorem simultaneous (I : Finset ι) (f : ι → Ω → ℚ) (q b : ι → ℚ)
    (r : ∀ i ∈ I, Risk μ (f i) (q i) (b i)) (ht : 0 ≤ t)
    (h : ∀ g, B g → ∃ i ∈ I, t ≤ |f i g - q i|) :
    μ.mass B * t^2 ≤ ∑ i ∈ I, b i := by
  refine (mul_le_mul_of_nonneg_right
    (μ.cover I (fun i g => t ≤ |f i g - q i|) h) (sq_nonneg t)).trans ?_
  rw [sum_mul]
  exact sum_le_sum (fun i hi => (r i hi).tail ht)

/-- Combine two potentially overlapping bad events under a common threshold. -/
theorem joined (ha : μ.mass A * t^2 ≤ x) (hb : μ.mass B * t^2 ≤ y)
    (h : ∀ g, D g → A g ∨ B g) : μ.mass D * t^2 ≤ x + y := by
  refine (mul_le_mul_of_nonneg_right (μ.union h) (sq_nonneg t)).trans ?_
  rw [add_mul]
  exact add_le_add ha hb

theorem discarded (hb : μ.mass (fun g => A g ∧ B g) * t^2 ≤ x) :
    μ.mass B * t^2 ≤ μ.mass (fun g => ¬ A g) * t^2 + x :=
  joined le_rfl hb fun _ h => or_iff_not_imp_left.mpr (fun hv => ⟨not_not.mp hv,h⟩)


theorem Risk.bad (r : Risk μ X u x) (ht : 0 ≤ t)
    (h : ∀ g, B g → t ≤ |X g - u|) :
    μ.mass B * t^2 ≤ x :=
  (mul_le_mul_of_nonneg_right (μ.mono h) (sq_nonneg t)).trans (r.tail ht)

theorem pair_bad (rx : Risk μ X u x) (ry : Risk μ Y v y) (ht : 0 ≤ t)
    (h : ∀ g, |X g - u| ≤ t → |Y g - v| ≤ t → ¬ B g) :
    μ.mass B * t^2 ≤ x + y := by
  refine joined (rx.tail ht) (ry.tail ht) ?_
  intro g hg
  by_cases hx : |X g - u| ≤ t
  · exact Or.inr (le_of_not_ge fun hy => h g hx hy hg)
  · exact Or.inl (le_of_not_ge hx)

theorem triple_bad (rx : Risk μ X u x) (ry : Risk μ Y v y)
    (rz : Risk μ Z w z) (ht : 0 ≤ t)
    (h : ∀ g, |X g - u| ≤ t → |Y g - v| ≤ t → |Z g - w| ≤ t → ¬ B g) :
    μ.mass B * t^2 ≤ x + y + z := by
  refine joined (pair_bad (B := fun g => ¬ (|X g - u| ≤ t ∧ |Y g - v| ≤ t))
    rx ry ht (fun _ hx hy => fun hn => hn ⟨hx,hy⟩)) (rz.tail ht) ?_
  intro g hg
  by_cases hxy : |X g - u| ≤ t ∧ |Y g - v| ≤ t
  · exact Or.inr (le_of_not_ge fun hz => h g hxy.1 hxy.2 hz hg)
  · exact Or.inl hxy

end ECPoints.Curve.Sampling.Moments

#print axioms ECPoints.Curve.Sampling.Moments.simultaneous
#print axioms ECPoints.Curve.Sampling.Moments.joined
#print axioms ECPoints.Curve.Sampling.Moments.discarded
#print axioms ECPoints.Curve.Sampling.Moments.Risk.bad
#print axioms ECPoints.Curve.Sampling.Moments.pair_bad
#print axioms ECPoints.Curve.Sampling.Moments.triple_bad
