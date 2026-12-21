import Bridge.ProcyclicSamplingTriple
import Bridge.ProcyclicSamplingVariance

/-!
# From indicator tests to squared error about a prescribed target

The center can be the mean predicted by a type frequency statement.
The bound separates the random variance from the bias caused by the
difference between actual and predicted type counts.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

variable {ι : Type*} {μ : Law Ω} {I J K : Finset ι} {H : ι → Ω → Prop}
    {w r : ι → ℚ} {p : ℕ} {u e : ℚ}

def widthBill (I : Finset ι) (e : ℚ) := I.card / (4:ℚ) + e^2
def threeBill (I J K : Finset ι) (e : ℚ) :=
  widthBill I e + widthBill J e + widthBill K e

theorem score_test (h₁ : Marginals μ I H r) (h₂ : Pairwise μ I H r)
    (bias : |center I w r - u| ≤ e) :
    Risk μ (score I H w) u ((spread I w r + e^2) * total μ) := by
  have h : Risk μ (score I H w) (center I w r) (spread I w r * total μ) :=
    (variance_exact μ I H w r h₁ h₂).le
  rw [add_mul]
  exact h.move (first_exact μ I H w r h₁) bias

theorem count_test (h₁ : Marginals μ I H r) (h₂ : Pairwise μ I H r)
    (bias : |(∑ i ∈ I, r i) - u| ≤ e) :
    Risk μ (fun g => successes I H g) u (widthBill I e * total μ) := by
  have h0 : |center I (fun _ => 1) r - u| ≤ e := by simpa [center] using bias
  exact ((score_test h₁ h₂ h0).congr (score_one I H)).mono
    (mul_le_mul_of_nonneg_right (add_le_add (spread_one I r) le_rfl) (total_nonneg μ))

structure Predictions (p : ℕ) (u e : ℚ) (I J K : Finset ι) (r : ι → ℚ) : Prop where
  first : |(∑ i ∈ I, r i) - u| ≤ e
  second : |(∑ i ∈ J, r i) - secondTarget p u| ≤ e
  selected : |(∑ i ∈ K, r i) - selectedTarget u| ≤ e


theorem Predictions.triple (w : Predictions p u e I J K r)
    (ti : Marginals μ I H r ∧ Pairwise μ I H r)
    (tj : Marginals μ J H r ∧ Pairwise μ J H r)
    (tk : Marginals μ K H r ∧ Pairwise μ K H r) :
    Triple μ p u (successes I H) (successes J H) (successes K H)
      (threeBill I J K e * total μ) := by
  refine ⟨_,_,_,?_,count_test ti.1 ti.2 w.first,count_test tj.1 tj.2 w.second,
    count_test tk.1 tk.2 w.selected⟩
  rw [threeBill,add_mul,add_mul]

omit [Fintype Ω] in
theorem successes_mono (s : K ⊆ I) (g : Ω) : successes K H g ≤ successes I H g :=
  card_le_card (filter_subset_filter _ s)

theorem threeBill_le (le : (I.card : ℚ) + J.card + K.card ≤ u) :
    threeBill I J K e ≤ u/4 + 3*e^2 := by
  unfold threeBill widthBill
  linarith only [le]

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.score_test
#print axioms ECPoints.Curve.Sampling.Moments.Counts.count_test
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Predictions.triple
#print axioms ECPoints.Curve.Sampling.Moments.Counts.successes_mono
#print axioms ECPoints.Curve.Sampling.Moments.Counts.threeBill_le
