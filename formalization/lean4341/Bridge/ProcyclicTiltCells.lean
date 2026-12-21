import Bridge.ProcyclicTiltTransfer
import Bridge.ProcyclicTiltRow

/-!
# Disintegration on the original marked sample

The statistic selecting the exposure cell and the row used for
comparison may be different. No relation between the two partitions
is required beyond the pointwise initial-height bound.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift ECPoints.Resample
variable {B C : Type} [Fintype B] (record : B → C)

def cell (y : B) := univ.filter fun z => record z = record y

theorem cells (P : B → Prop) :
    (∑ y, rate (cell record y) P) = ECPoints.Drift.mass (univ.filter P) := by
  let I := univ.image record
  have hm : ∀ y ∈ univ, record y ∈ I := fun _ h => mem_image_of_mem record h
  rw [← sum_fiberwise_of_maps_to hm]
  have h : ECPoints.Drift.mass (univ.filter P) =
      ∑ y, if P y then (1 : ℚ) else 0 := by simp [ECPoints.Drift.mass]
  rw [h,← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun i _ => ?_
  let U := univ.filter fun z => record z = i
  have eq : (∑ y ∈ U, rate (cell record y) P) = ∑ _ ∈ U, rate U P :=
    sum_congr rfl fun y hy => by rw [cell,(mem_filter.mp hy).2]
  rw [eq,sum_const,nsmul_eq_mul]
  change ECPoints.Drift.mass U * rate U P = _
  rw [mass_rate]
  simp [ECPoints.Drift.mass,U]


theorem total_cells (P : B → Prop) (w : ℚ) :
    (∑ y, w * rate (cell record y) P) = Selmer.Support.mass (fun _ : B => w) P := by
  rw [← mul_sum,cells,Selmer.Support.mass,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_comm _ _

theorem mass_uniform (P : B → Prop) :
    Selmer.Support.mass (fun _ : B => (1:ℚ) / Fintype.card B) P =
      rate univ P := by
  rw [Selmer.Support.mass,← sum_filter,sum_const,nsmul_eq_mul,
    rate,ECPoints.Drift.mass,ECPoints.Drift.mass,card_univ,← mul_div_assoc,mul_one]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.cells
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.total_cells
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.mass_uniform
