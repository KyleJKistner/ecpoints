import Bridge.PowerLocalConditioning

/-!
# Concentration from approximate single and pair probabilities

The center is the sum of the proposed frequencies. Diagonal terms cost at
most the expected number of hits. Off the diagonal a relative upper bound
is sufficient for the second moment.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ECPoints.PowerLocal.ApproxCounts
open Conditioning
open scoped Classical BigOperators

variable {Ω ι : Type*} (I : Finset ι) (H : ι → Ω → Prop) (w : ι → ℝ)

def count (x : Ω) : ℝ := ∑ i ∈ I, if H i x then (1 : ℝ) else 0

def mass : ℝ := ∑ i ∈ I, w i

theorem count_eq_card (x : Ω) :
    count I H x = ((I.filter fun i => H i x).card : ℝ) :=
  Finset.sum_boole (fun i => H i x) I

theorem mass_nonneg (hw : ∀ i ∈ I, 0 ≤ w i) : 0 ≤ mass I w :=
  Finset.sum_nonneg hw

abbrev Singles (ε : ℝ) : Prop :=
  ∀ i ∈ I, |prob (H i) - w i| ≤ ε * w i

abbrev Pairs (ε : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    |prob (fun x => H i x ∧ H j x) - w i * w j| ≤ ε * (w i * w j)

section Moments
variable [Fintype Ω] {ε : ℝ}

theorem first :
    (𝔼 x, count I H x) = ∑ i ∈ I, prob (H i) := by
  simp only [count, Finset.expect_sum_comm, prob_eq_expect]

theorem first_error (h₁ : Singles I H w ε) :
    |(𝔼 x, count I H x) - mass I w| ≤ ε * mass I w := by
  rw [first, mass, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h₁)

theorem second :
    (𝔼 x, count I H x ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, prob (fun x => H i x ∧ H j x) := by
  simp only [count, sq, Finset.sum_mul_sum, Finset.expect_sum_comm, prob_eq_expect]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.expect_congr rfl fun x _ => ?_
  by_cases hi : H i x <;> by_cases hj : H j x <;> simp [hi, hj]

theorem second_le (hε : 0 ≤ ε) (h₁ : Singles I H w ε) (h₂ : Pairs I H w ε) :
    (𝔼 x, count I H x ^ 2) ≤ (1 + ε) * mass I w ^ 2 + (1 + ε) * mass I w := by
  rw [second, mass, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  have hd : (1 + ε) * w i =
      ∑ j ∈ I, if j = i then (1 + ε) * w i else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left hi]
  rw [hd, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases he : i = j
  · subst j
    simp only [and_self, ite_eq_left, eq_self]
    have hdiag := (abs_le.mp (h₁ i hi)).2
    have hsq := mul_nonneg (add_nonneg zero_le_one hε) (mul_self_nonneg (w i))
    linarith only [hdiag, hsq]
  · rw [ite_eq_right (Ne.symm he), add_zero]
    linarith only [(abs_le.mp (h₂ i hi j hj he)).2]

theorem centered_second_le (hε : 0 ≤ ε) (hw : ∀ i ∈ I, 0 ≤ w i)
    (h₁ : Singles I H w ε) (h₂ : Pairs I H w ε) :
    (𝔼 x, (count I H x - mass I w) ^ 2) ≤
      (1 + ε) * mass I w + 3 * ε * mass I w ^ 2 := by
  have hm := mass_nonneg I w hw
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_empty, zero_div]
    positivity
  | inr h =>
    have low := mul_le_mul_of_nonneg_left (abs_le.mp (first_error I H w h₁)).1 hm
    simp only [sub_sq, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      ← Finset.expect_mul, ← Finset.mul_expect, Fintype.expect_const]
    linarith only [low, second_le I H w hε h₁ h₂]

theorem tail_le_second {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 * prob (fun x => t ≤ |count I H x - mass I w|) ≤
      𝔼 x, (count I H x - mass I w) ^ 2 := by
  rw [prob_eq_expect, Finset.mul_expect]
  refine Finset.expect_le_expect fun x _ => ?_
  split
  · rename_i h
    rw [mul_one]
    exact sq_le_sq.mpr ((abs_of_nonneg ht).le.trans h)
  · rw [mul_zero]
    exact sq_nonneg _

end Moments

/-- A uniform finite tail bound, including the empty sample and t = 0. -/
theorem tail_le [Finite Ω] {ε t : ℝ} (hε : 0 ≤ ε) (hw : ∀ i ∈ I, 0 ≤ w i)
    (h₁ : Singles I H w ε) (h₂ : Pairs I H w ε) (ht : 0 ≤ t) :
    t ^ 2 * prob (fun x => t ≤ |count I H x - mass I w|) ≤
      (1 + ε) * mass I w + 3 * ε * mass I w ^ 2 := by
  let : Fintype Ω := Fintype.ofFinite Ω
  exact (tail_le_second I H w ht).trans (centered_second_le I H w hε hw h₁ h₂)

end ECPoints.PowerLocal.ApproxCounts
