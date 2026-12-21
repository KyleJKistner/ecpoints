import Bridge.ProcyclicSamplingPredictions

/-!
# Converting type frequencies to the three nominal effective counts

The grid is finite. Only positive projected orders are included.
The type counts and the common bound on their errors are inputs.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

variable {ι C : Type*} {I J K : Finset ι} {A : Finset C} {kind : ι → C}
    {w : C → ℚ} {q e : ℚ}

def multiplicity (I : Finset ι) (kind : ι → C) (c : C) : ℕ :=
  (I.filter fun i => kind i = c).card

theorem grouped (maps : ∀ i ∈ I, kind i ∈ A) (w : C → ℚ) :
    (∑ i ∈ I, w (kind i)) = ∑ c ∈ A, (multiplicity I kind c : ℚ) * w c := by
  rw [← sum_fiberwise_of_maps_to' maps w]
  exact sum_congr rfl fun c _ => by simp only [sum_const,nsmul_eq_mul,multiplicity]

structure Grid (I : Finset ι) (A : Finset C) (kind : ι → C) (q e : ℚ) : Prop where
  maps : ∀ i ∈ I, kind i ∈ A
  error : ∀ c ∈ A, |(multiplicity I kind c : ℚ) - q| ≤ e

theorem Grid.bias (g : Grid I A kind q e) (pos : ∀ c ∈ A, 0 ≤ w c) :
    |(∑ i ∈ I, w (kind i)) - q * ∑ c ∈ A, w c| ≤ e * ∑ c ∈ A, w c := by
  rw [grouped g.maps w,mul_sum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun c hc => ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg (pos c hc)]
  exact mul_le_mul_of_nonneg_right (g.error c hc) (pos c hc)

def alpha (p : ℕ) (A : Finset C) (w : C → ℚ) := (∑ c ∈ A, w c) / p

variable (p : ℕ) (T : ℚ)

def baseMass := T / p


theorem predicted (first : Grid I A kind (baseMass p T) e)
    (second : Grid J A kind (secondTarget p (baseMass p T)) e)
    (selected : Grid K A kind (selectedTarget (baseMass p T)) e)
    (pos : ∀ c ∈ A, 0 ≤ w c) :
    Predictions p (alpha p A w*T) (e * ∑ c ∈ A, w c) I J K (fun i => w (kind i)) := by
  let m := ∑ c ∈ A, w c
  have h₁ : alpha p A w * T = baseMass p T * m := by
    unfold alpha baseMass m
    ring
  have h₂ : secondTarget p (alpha p A w*T) = secondTarget p (baseMass p T) * m := by
    rw [h₁]
    unfold secondTarget
    ring
  have h₃ : selectedTarget (alpha p A w*T) = selectedTarget (baseMass p T) * m := by
    rw [h₁]
    unfold selectedTarget
    ring
  constructor
  · rw [h₁]; exact first.bias pos
  · rw [h₂]; exact second.bias pos
  · rw [h₃]; exact selected.bias pos

theorem alpha_pos (hp : 0 < p) (nonempty : A.Nonempty) (pos : ∀ c ∈ A, 0 < w c) :
    0 < alpha p A w :=
  div_pos (sum_pos pos nonempty) (Nat.cast_pos.mpr hp)

theorem alpha_eq_count {B : Finset ℕ} {k : C → ℕ}
    (maps : ∀ c ∈ A, k c ∈ B) (rate : ℕ → ℚ) :
    alpha p A (fun c => rate (k c)) =
      (∑ j ∈ B, (multiplicity A k j : ℚ) * rate j) / p := by
  rw [alpha,grouped maps rate]

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.grouped
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Grid.bias
#print axioms ECPoints.Curve.Sampling.Moments.Counts.predicted
#print axioms ECPoints.Curve.Sampling.Moments.Counts.alpha_pos
#print axioms ECPoints.Curve.Sampling.Moments.Counts.alpha_eq_count
