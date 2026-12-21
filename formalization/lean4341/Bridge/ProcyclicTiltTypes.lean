import Bridge.ProcyclicTiltSchedule

/-!
# Weighted counts by inertia type

The selected order may be any permutation, with repeated types and
with labels already translated by the other conductor factors.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

theorem nominal_sum (t : List (Subgroup G))
    (active : ∀ C ∈ t, C ∈ Margin.active π) :
    ((t.map (probability p d π)).sum : ℝ) =
      ∑ C ∈ Margin.active π, Margin.weight π C * t.count C := by
  have sub : t.toFinset ⊆ Margin.active π :=
    fun C hc => active _ (List.mem_toFinset.mp hc)
  have h : ∀ C ∈ Margin.active π, C ∉ t.toFinset →
      Margin.weight π C * (t.count C:ℝ) = 0 := by
    intro C _ hc
    rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hc),Nat.cast_zero,mul_zero]
  rw [sum_list_map_count,Rat.cast_sum,← sum_subset sub h]
  apply sum_congr rfl
  intro C _
  rw [nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast,probability_eq,mul_comm]

variable {L I : Type} [Fintype I]

theorem outside_sum (e : L ≃ (I → (M))) (C : I → Subgroup G)
    (hc : ∀ i, C i ∈ Margin.active π)
    (w : I → ℕ) (hw : ∀ i, w i ≤ 2)
    (c : ℕ) (t : List (Subgroup G)) (j : ℕ) :
    (schedule p d π e C hc w hw c t).amount j =
      ∑ D ∈ Margin.active π, Margin.weight π D *
        ((univ.filter (fun i => w i = j ∧ C i = D)).card:ℝ) := by
  rw [projected_amount,← sum_filter]
  have maps : ∀ i ∈ univ.filter (fun i => w i = j), C i ∈ Margin.active π :=
    fun i _ => hc i
  rw [← sum_fiberwise_of_maps_to' maps (Margin.weight π)]
  apply sum_congr rfl
  intro D _
  rw [filter_filter,sum_const,nsmul_eq_mul,mul_comm]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.nominal_sum
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.outside_sum
