import Bridge.PowerLocalConditioning

/-!
# Charging a joint assignment against a marginal

A bound on the marginal on a subset of primes suffices for an upper
estimate on the joint law. The price is an enlarged comparison weight,
not an increased total variation error. No regularity of the projection
or independence of the omitted coordinates is required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ECPoints.PowerLocal.Replacement.Marginal
open Finset ECPoints.PowerLocal.Conditioning
open scoped Classical

variable {W V U : Type*} [Fintype W] [Fintype V] [Fintype U]
  (f : W → V) (π : V → U)

omit [Fintype V] in
theorem event (S : Finset V) :
    ∑ v ∈ S, prob (fun w => f w = v) = prob (fun w => f w ∈ S) := by
  simp only [prob_eq_expect, Fintype.expect_eq_sum_div_card, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_comm]
  refine congrArg (· * (Fintype.card W : ℝ)⁻¹) (sum_congr rfl (fun w _ => ?_))
  simp [Finset.sum_ite_eq]

omit [Fintype V] [Fintype U] in
theorem image_event (S : Finset V) :
    ∑ v ∈ S, prob (fun w => f w = v) ≤
      ∑ u ∈ S.image π, prob (fun w => π (f w) = u) := by
  rw [event, event (fun w => π (f w))]
  simp only [prob_eq_expect, Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right (sum_le_sum (fun w _ => ?_)) (Nat.cast_nonneg _)
  by_cases h : f w ∈ S
  · simp [h,mem_image_of_mem π h]
  · simp only [ite_eq_right h]
    split <;> norm_num

variable [Nonempty V] [Nonempty U]

theorem compare (L : ℕ) (size : Fintype.card V ≤ L * Fintype.card U) :
    ∑ v, max (prob (fun w => f w = v) - L / (Fintype.card V : ℝ)) 0 ≤
      ∑ u, max (prob (fun w => π (f w) = u) - 1 / (Fintype.card U : ℝ)) 0 := by
  let b := (L : ℝ) / Fintype.card V
  let a := 1 / (Fintype.card U : ℝ)
  have hab : a ≤ b := by
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card U)
      (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card V)).mpr
    rw [one_mul]
    exact_mod_cast size
  let S := univ.filter fun v => b < prob (fun w => f w = v)
  let T := S.image π
  have hcard : (T.card : ℝ) * a ≤ S.card * b :=
    mul_le_mul (Nat.cast_le.mpr card_image_le) hab (by unfold a; positivity) (Nat.cast_nonneg _)
  calc
    _ = ∑ v ∈ S, (prob (fun w => f w = v) - b) := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl (fun v _ => ?_)
      by_cases h : b < prob (fun w => f w = v)
      · rw [ite_eq_left h]; exact max_eq_left (sub_nonneg.mpr h.le)
      · rw [ite_eq_right h]; exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
    _ ≤ ∑ u ∈ T, (prob (fun w => π (f w) = u) - a) := by
      rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      exact sub_le_sub (image_event f π S) hcard
    _ ≤ ∑ u ∈ T, max (prob (fun w => π (f w) = u) - a) 0 :=
      sum_le_sum (fun _ _ => le_max_left _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _)


theorem total_variation [Nonempty W] :
    ∑ v, max (prob (fun w => f w = v) - 1 / (Fintype.card V : ℝ)) 0 =
      (∑ v, |prob (fun w => f w = v) - 1 / (Fintype.card V : ℝ)|) / 2 := by
  let g v := prob (fun w => f w = v) - 1 / (Fintype.card V : ℝ)
  have hv : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz : ∑ v, g v = 0 := by
    unfold g
    rw [sum_sub_distrib,event,sum_const,card_univ,nsmul_eq_mul,mul_one_div_cancel hv]
    simp [prob_eq_expect]
  have hd (x : ℝ) : max x 0 = (|x| + x) / 2 := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h]; ring
    · rw [max_eq_left h,abs_of_nonneg h]; ring
  change ∑ v, max (g v) 0 = (∑ v, |g v|) / 2
  simp_rw [hd]
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, hz, add_zero]

theorem joint [Nonempty W] (L : ℕ) (size : Fintype.card V ≤ L * Fintype.card U) :
    ∑ v, max (prob (fun w => f w = v) - L / (Fintype.card V : ℝ)) 0 ≤
      (∑ u, |prob (fun w => π (f w) = u) - 1 / (Fintype.card U : ℝ)|) / 2 :=
  (compare f π L size).trans_eq (total_variation (π ∘ f))

end ECPoints.PowerLocal.Replacement.Marginal

#print axioms ECPoints.PowerLocal.Replacement.Marginal.joint
