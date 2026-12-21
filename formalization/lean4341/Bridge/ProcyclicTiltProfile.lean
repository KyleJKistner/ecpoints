import Bridge.ProcyclicTiltUpper
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Exact product of the outside width costs
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


variable {ι M : Type} [Fintype ι] [Fintype M]
    (j : ι → ℕ) (hit : ι → M → Prop) (θ : ι → ℚ)

def bump (i : ι) := (base ^ j i - 1) * θ i

def height (c : ℕ) (z : ι → M) : ℕ :=
  c + ∑ i, if hit i (z i) then j i else 0

def multiplier (c : ℕ) (t : List ℚ) :=
  decay (t.map ECPoints.Drift.lower) * (base^c * ∏ i, (1 + bump j θ i))

variable (local_frequency : ∀ i, (Fintype.card {y // hit i y} : ℚ) =
    Fintype.card M * θ i)

omit [Fintype ι] in
theorem bump_nonneg (hn : ∀ i, 0 ≤ θ i) (i : ι) : 0 ≤ bump j θ i :=
  mul_nonneg (sub_nonneg.mpr (one_le_pow₀ one_le)) (hn i)

include local_frequency
omit [Fintype ι] in
theorem price (i : ι) :
    (∑ y, base ^ (if hit i y then j i else 0)) =
      Fintype.card M * (1 + bump j θ i) := by
  have split (y : M) : base ^ (if hit i y then j i else 0) =
      1 + if hit i y then base ^ j i - 1 else 0 := by
    by_cases h : hit i y <;> simp [h]
  simp only [split,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    card_univ,← Fintype.card_subtype,local_frequency]
  unfold bump
  ring

theorem cost (c : ℕ) :
    (∑ z, base ^ height j hit c z) =
      Fintype.card (ι → M) * (base^c * ∏ i, (1 + bump j θ i)) := by
  have h := Fintype.prod_sum (fun i y => base ^ (if hit i y then j i else 0))
  simp only [price j hit θ local_frequency,prod_mul_distrib,prod_const,card_univ] at h
  simp only [height,pow_add,← prod_pow_eq_pow_sum,← mul_sum,← h,
    Fintype.card_fun,Nat.cast_pow]
  ring

theorem profile_budget {L : Type} [Fintype L] (e : L ≃ (ι → M)) (c : ℕ)
    {t : List ℚ} (ht : Selmer.Drift.Valid t) (small : multiplier j θ c t ≤ 1) :
    Budget t (fun z => base^height j hit c (e z)) := by
  refine ⟨ht,fun _ => pow_nonneg positive.le _,?_⟩
  rw [Equiv.sum_comp e (fun z => base^height j hit c z),cost j hit θ local_frequency,
    Fintype.card_congr e,mul_left_comm]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) small

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.bump_nonneg
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.price
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.cost

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.profile_budget
