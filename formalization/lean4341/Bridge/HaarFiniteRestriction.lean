import Bridge.HaarFiniteHistory

/-!
# From pre-bit histories to retained fair switches

The loss on a marked event equals the initial missing mass on that event
plus its rejected contribution. No independence between the rejection
event and the switched result is used. Completing the subdistribution
by uniform matrix noise leaves every marked event with its exact mass.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement Selmer
open scoped Classical

namespace PreBits

variable {α H B T : Type*} {S : Set α} [Fintype H] [Fintype B]
  (D : PreBits S H B) (good : H → Prop)

private theorem weight_sum (x : α) :
    (∑ h : {h // good h}, ∑ b, if D.draw h.1 b = x then
      (Nat.card S : ℝ) * ((D.weight h.1 / Fintype.card B : ℚ) : ℝ) else 0) =
      (Nat.card S : ℝ) * (D.contribution good x : ℝ) := by
  rw [contribution, ← Finset.sum_filter, Finset.sum_subtype _ (p := good) (fun _ => by simp)]
  simp only [Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero,
    Finset.mul_sum, mul_ite, mul_zero]
  infer_instance

variable [Nonempty B] (code : {h // good h} → B → T)

/-- Retain exactly the good histories. The factor card(S) puts their
weights in units of the probability of one marked point. -/
def restrict : Switches S T {h // good h} B where
  weight h := (Nat.card S : ℝ) * ((D.weight h.1 / Fintype.card B : ℚ) : ℝ)
  draw h := D.draw h.1
  code := code
  mem h := D.mem h.1
  nonneg h := mul_nonneg (Nat.cast_nonneg _)
    (Rat.cast_nonneg.mpr (div_nonneg (D.nonneg _) (Nat.cast_nonneg _)))
  dominated x := by
    rw [D.weight_sum good x]
    have h : (Nat.card S : ℚ) * D.contribution good x ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left ((D.contribution_le good x).trans (D.dominated x))
        (Nat.cast_nonneg _)).trans ?_
      rw [← mul_div_assoc, mul_one]
      exact div_self_le_one _
    exact_mod_cast h

theorem retained_eq (x : α) :
    (D.restrict good code).retained x = (Nat.card S : ℝ) * (D.contribution good x : ℝ) :=
  D.weight_sum good x

/-- The part missing before the paired experiment was run. -/
def initialLoss (keep : α → Prop) : ℝ :=
  uniformProb S keep - ∑' x : S, if keep x.1 then (D.original x.1 : ℝ) else 0

/-- The part removed by selecting good histories, on the specified event. -/
def rejected (keep : α → Prop) : ℝ :=
  ∑' x : S, if keep x.1 then (D.contribution (fun h => ¬good h) x.1 : ℝ) else 0

/-- No change of denominator after restricting the sample. -/
theorem discarded_eq (hS : S.Finite) (hN : S.Nonempty) (keep : α → Prop) :
    (D.restrict good code).discarded keep = D.initialLoss keep + D.rejected good keep := by
  let := hS.fintype
  let : Nonempty S := hN.to_subtype
  have hn : (Nat.card S : ℝ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have each (x : S) : (if keep x.1 then 1 - (D.restrict good code).retained x.1 else 0) =
      (if keep x.1 then 1 else 0) -
      (Nat.card S : ℝ) * (if keep x.1 then (D.original x.1 : ℝ) else 0) +
      (Nat.card S : ℝ) *
        (if keep x.1 then (D.contribution (fun h => ¬good h) x.1 : ℝ) else 0) := by
    by_cases hk : keep x.1
    · simp only [hk, ↓reduceIte, retained_eq, ← D.contribution_split good x.1, Rat.cast_add]
      ring
    · simp [hk]
  rw [Switches.discarded, initialLoss, rejected, prob_eq_expect hS keep]
  simp only [uniformExpect, tsum_fintype, each, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, add_div, sub_div, mul_div_cancel_left₀ _ hn]

omit [Nonempty B] in
theorem rejected_nonneg (hS : S.Finite) (keep : α → Prop) : 0 ≤ D.rejected good keep := by
  let := hS.fintype
  rw [rejected, tsum_fintype]
  refine Finset.sum_nonneg fun x _ => ?_
  split
  · exact Rat.cast_nonneg.mpr (D.contribution_nonneg _ _)
  · exact le_rfl

theorem rejected_le (hS : S.Finite) (keep : α → Prop) :
    D.rejected good keep ≤ (Support.mass D.weight (fun h => ¬good h) : ℝ) := by
  let := hS.fintype
  rw [rejected, tsum_fintype, ← D.sum_contribution, Rat.cast_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  · exact Rat.cast_nonneg.mpr (D.contribution_nonneg _ _)

theorem discarded_le (hS : S.Finite) (hN : S.Nonempty) (keep : α → Prop) :
    (D.restrict good code).discarded keep ≤
      D.initialLoss keep + (Support.mass D.weight (fun h => ¬good h) : ℝ) := by
  rw [D.discarded_eq good code hS hN]
  exact add_le_add le_rfl (D.rejected_le good hS keep)

/-- Exact marked marginal after uniform completion of all missing mass. -/
theorem completed_marginal [AddCommGroup T] [Fintype T] (hS : S.Finite) (P : α → Prop) :
    uniformExpect S (fun x => ∑ t,
      if P x then (D.restrict good code).kernel.weight x t else 0) = uniformProb S P := by
  rw [prob_eq_expect hS]
  apply congrArg (uniformExpect S)
  funext x
  by_cases hx : P x <;> simp [hx, Kernel.total]

end PreBits
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.PreBits.retained_eq
#print axioms ECPoints.Conductor.HaarFinite.PreBits.discarded_eq
#print axioms ECPoints.Conductor.HaarFinite.PreBits.discarded_le
#print axioms ECPoints.Conductor.HaarFinite.PreBits.completed_marginal
