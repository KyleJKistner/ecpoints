import Bridge.ProcyclicSamplingThin

/-!
# Three separate thin tests and the common exceptional event

The overlap of the first and third candidate sets imposes
no compatibility constraint on their covariance.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

structure Regular (μ : Law Ω) (a b c : Ω → ℕ) (x y z : ℚ) : Prop where
  first : Thin μ a x
  second : Thin μ b y
  selected : Thin μ c z

def Accurate (p : ℕ) (T α e : ℝ) (x y z : ℚ) :=
  near T α e x ∧ near T (α/((p:ℝ)^2-1)) e y ∧ near T (19*α/20) e z

def regularCost (p : ℕ) (α e : ℝ) :=
  scaleCost α e + (scaleCost (α/((p:ℝ)^2-1)) e + scaleCost (19*α/20) e)

theorem regularCost_nonneg (p : ℕ) (α : ℝ) {e : ℝ} (he : 0 < e) :
    0 ≤ regularCost p α e :=
  add_nonneg (scale_nonneg _ he) (add_nonneg (scale_nonneg _ he) (scale_nonneg _ he))

variable {μ : Law Ω} {a b c : Ω → ℕ} {x y z : ℚ} {p : ℕ} {T α e : ℝ}

theorem Regular.bound (r : Regular μ a b c x y z)
    (ht : 0 < T) (he : 0 < e) (ok : Accurate p T α e x y z) :
    (μ.mass (fun g => ¬ Within p T α e (a g) (b g) (c g)) : ℝ) ≤
      regularCost p α e / T := by
  have join {P Q : Ω → Prop} :
      (μ.mass (fun g => ¬ (P g ∧ Q g)) : ℝ) ≤
        (μ.mass (fun g => ¬ P g) : ℝ) + μ.mass (fun g => ¬ Q g) := by
    rw [← Rat.cast_add]
    exact Rat.cast_le.mpr (μ.union fun _ h => not_and_or.mp h)
  unfold Within
  rw [regularCost,add_div,add_div]
  refine join.trans (add_le_add (r.first.cost ht he ok.1)
    (join.trans (add_le_add (r.second.cost ht he ok.2.1) (r.selected.cost ht he ok.2.2))))

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Regular.bound
#print axioms ECPoints.Curve.Sampling.Moments.Counts.regularCost_nonneg
