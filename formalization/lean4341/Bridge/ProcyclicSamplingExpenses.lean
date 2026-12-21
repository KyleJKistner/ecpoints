import Bridge.ProcyclicSamplingScale

/-!
# Real error estimates after a single retained-data comparison

The total weight of all failed retained histories can be
added separately. A fixed positive threshold e is interpreted after
division of the three counts by T.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

open ECPoints.Resample
variable {D : Type} [Fintype D] {L : D → Type} [∀ d, Fintype (L d)]
    (f : ∀ d, Fibre (L d))
    {p c : ℕ} {u : ℚ} {n₁ n₂ m h : ∀ d, L d → ℕ}
    {A : D → ℚ} {b : D → ℚ} {P : ∀ d, L d → Prop}

variable {T ε α : ℝ}

theorem old_nonneg (P : ∀ d, L d → Prop) : 0 ≤ oldMass f P := by
  unfold oldMass Selmer.Support.mass
  refine sum_nonneg fun i _ => ?_
  split
  · exact (f i.1).pos i.2
  · exact le_rfl

theorem row_real {s : ℝ}
    (h : ∀ d, ((counting (L d)).mass (P d) : ℝ) * s^2 ≤ b d) :
    (oldMass f P : ℝ) * s^2 ≤ (bill f : ℝ) * s^2 + average f b := by
  have t : (oldMass f P : ℝ) ≤ ((bill f + average f (fun d => (counting (L d)).mass (P d)) : ℚ) : ℝ) := Rat.cast_le.mpr (row_cost f P)
  refine (mul_le_mul_of_nonneg_right t (sq_nonneg s)).trans ?_
  rw [Rat.cast_add,add_mul]
  apply add_le_add le_rfl
  unfold average
  push_cast
  rw [sum_mul]
  exact sum_le_sum fun d _ => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h d) (Rat.cast_nonneg.mpr (row_nonneg _))


theorem normalized_bound {h z a : ℝ} (ht : 0 < T) (he : 0 < ε)
    (h₀ : z * (ε/2*T)^2 ≤ a * (ε/2*T)^2 + h) :
    z ≤ a + h / T^2 / (ε/2)^2 := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (sq_pos_of_pos (half_pos he)),
    le_div_iff₀ (sq_pos_of_pos ht)]
  linarith only [h₀]

theorem row_scaled
    (q : ∀ d, Triple (counting (L d)) p u (n₁ d) (n₂ d) (m d) (b d))
    (ht : 0 < T) (he : 0 < ε) (fit : Fits p T α ε u) :
    (oldMass f (fun d g => ¬ Within p T α ε (n₁ d g) (n₂ d g) (m d g)) : ℝ) ≤
      (bill f : ℝ) + (average f b : ℝ) / T^2 / (ε/2)^2 :=
  normalized_bound ht he (row_real f (fun d => (q d).within _ ht he fit))

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.old_nonneg
#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_real
#print axioms ECPoints.Curve.Sampling.Moments.Counts.normalized_bound
#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_scaled
