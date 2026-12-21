import Bridge.ProcyclicTiltProfile

/-!
# Logarithmic upper bounds for the three-halves multiplier
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift Selmer.Drift

theorem decay_le {t : List ℚ} (ht : Valid t) :
    (decay (t.map lower) : ℝ) ≤ Real.exp (-(55/243) * (t.sum : ℝ)) := by
  induction t with
  | nil => simp [decay]
  | cons f t ih =>
    have hv : Valid t := fun x h => ht x (List.mem_cons_of_mem f h)
    have h₀ : 0 ≤ (decay (t.map lower) : ℝ) :=
      Rat.cast_nonneg.mpr (interval (valid_lower hv)).1
    have h := Real.add_one_le_exp (-(55/243)*(f:ℝ))
    rw [List.sum_cons,List.map_cons,decay]
    rw [lower]
    push_cast only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    rw [mul_add,Real.exp_add]
    exact mul_le_mul (by linarith only [h]) (ih hv) h₀ (Real.exp_pos _).le

theorem base_le (c : ℕ) :
    ((base^c : ℚ) : ℝ) ≤ Real.exp (c/2) := by
  have h := Real.add_one_le_exp (1/2)
  have e : (base:ℝ) ≤ Real.exp (1/2) := by
    unfold base
    push_cast
    linarith only [h]
  rw [Rat.cast_pow,show (c:ℝ)/2 = c*(1/2) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Rat.cast_nonneg.mpr positive.le) e _


variable {ι : Type} [Fintype ι] (j : ι → ℕ) (θ : ι → ℚ)

theorem multiplier_le {t : List ℚ} (ht : Valid t) (c : ℕ) (hn : ∀ i, 0 ≤ θ i) :
    (multiplier j θ c t : ℝ) ≤ Real.exp
      ((c:ℝ)/2 + (∑ i, (bump j θ i : ℝ)) - 55/243 * (t.sum:ℝ)) := by
  let m := ∏ i, (1 + (bump j θ i : ℝ))
  have h₀ (i : ι) : 0 ≤ 1 + (bump j θ i : ℝ) :=
    add_nonneg zero_le_one (Rat.cast_nonneg.mpr (bump_nonneg j θ hn i))
  have le : m ≤ Real.exp (∑ i, (bump j θ i : ℝ)) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => h₀ i) (fun _ _ => by
      rw [add_comm]
      exact Real.add_one_le_exp _)
  have nm : 0 ≤ m := prod_nonneg (fun i _ => h₀ i)
  have hx : (multiplier j θ c t : ℝ) =
      (decay (t.map lower) : ℝ) * (((base^c : ℚ) : ℝ) * m) := by
    unfold m multiplier
    push_cast
    rfl
  rw [hx,sub_eq_neg_add,← neg_mul,Real.exp_add,Real.exp_add]
  exact mul_le_mul (decay_le ht) (mul_le_mul (base_le c) le nm (Real.exp_pos _).le)
    (mul_nonneg (Rat.cast_nonneg.mpr (pow_nonneg positive.le _)) nm) (Real.exp_pos _).le

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.decay_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.base_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.multiplier_le
