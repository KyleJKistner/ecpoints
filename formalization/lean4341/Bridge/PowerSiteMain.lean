import Bridge.PowerSitePrefix
import Bridge.ProcyclicLogIncrement

/-!
# A canonical main term on every occupied geometric interval

The support of a silent site supplies an index in the finite list.
This alone puts both endpoints in (1,X] when X > 1.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.PowerLocal.Box.Silent
open ECPoints.Statement ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Conductor.HaarFinite.Tame ECPoints.PowerLocal.Replacement
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical Topology
variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet}
  {Y X : ℝ} {x : Sample G S Y} {w : Nat.Primes → ℕ} {C : Subgroup G}
  (A : Silent X x w C)

theorem left_gt_one (hx : 1 < X) : 1 < A.left := by
  apply lt_of_lt_of_le _ A.left_lower
  unfold Selected.lower
  have h := Real.log_pos hx
  exact Real.one_lt_exp_iff.mpr (by positivity)

theorem right_le_quarter (hx : 1 < X) : A.right ≤ X ^ (1 / 4 : ℝ) := by
  have h := Real.log_pos hx
  have hmin : 0 < Selected.lower X := Real.exp_pos _
  have hr : 0 < (Real.log X)⁻¹ ^ 2 := by positivity
  have hi : A.first.val < geomCount (Selected.lower X) (X ^ (1 / 4 : ℝ))
      ((Real.log X)⁻¹ ^ 2) :=
    Finset.mem_range.mp (occupied_subset X x A.first.property)
  apply geomEnd_succ_le_max hmin _ hr hi
  have one : 1 ≤ geomCount (Selected.lower X) (X ^ (1 / 4 : ℝ))
      ((Real.log X)⁻¹ ^ 2) := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hi)
  have hp := Real.log_pos (lt_add_of_pos_right 1 hr)
  have hu := (le_div_iff₀ hp).mp ((Nat.one_le_floor_iff _).mp one)
  have ht : 0 < Real.log (X ^ (1 / 4 : ℝ) / Selected.lower X) :=
    (mul_pos zero_lt_one hp).trans_le hu
  have hx' := zero_lt_one.trans hx
  have hratio : 0 ≤ X ^ (1 / 4 : ℝ) / Selected.lower X := by positivity
  simpa only [one_mul] using (le_div_iff₀ hmin).mp ((Real.log_pos_iff hratio).mp ht).le

theorem main_growth (hx : 1 < X) :
    (A.right-A.left) / Real.log X ≤ primeMain A.right - primeMain A.left := by
  exact prime_increment (A.left_gt_one hx) A.ordered
    ((A.right_le_quarter hx).trans (Real.rpow_le_self_of_one_le hx.le (by norm_num)))

end ECPoints.PowerLocal.Box.Silent

#print axioms ECPoints.PowerLocal.Box.Silent.right_le_quarter
#print axioms ECPoints.PowerLocal.Box.Silent.main_growth
