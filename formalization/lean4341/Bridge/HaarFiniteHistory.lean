import Bridge.HaarFiniteSwitch
import Selmer.Support
import Selmer.Trials

/-!
# Restricting the histories before sampling the switch bits

The rational weights have the same units as Selmer.Boxes.paired. A good
history is selected before sampling the bits. At each marked point, the
retained and rejected contributions add to its original mass. In particular
restricting to successful histories involves no conditional renormalization.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement Selmer
open scoped Classical

/-- A finite experiment before sampling fair bits. In a product of boxes
each fixed mask recovers the same marginal on the original retained boxes. -/
structure PreBits {α : Type*} (S : Set α) (H B : Type*) [Fintype H] where
  weight : H → ℚ
  draw : H → B → α
  original : α → ℚ
  mem : ∀ h b, draw h b ∈ S
  nonneg : ∀ h, 0 ≤ weight h
  fixed : ∀ b x, Support.mass weight (fun h => draw h b = x) = original x
  dominated : ∀ x, original x ≤ 1 / (Nat.card S : ℚ)

namespace PreBits

variable {α H B T : Type*} {S : Set α} [Fintype H] [Fintype B]
  (D : PreBits S H B)

/-- Marginal on a marked point contributed by the indicated histories. -/
def contribution (good : H → Prop) (x : α) : ℚ :=
  ∑ h, if good h then ∑ b, if D.draw h b = x then D.weight h / Fintype.card B else 0 else 0

theorem contribution_nonneg (good : H → Prop) (x : α) : 0 ≤ D.contribution good x := by
  refine Finset.sum_nonneg fun h _ => ?_
  split
  · refine Finset.sum_nonneg fun b _ => ?_
    split
    · exact div_nonneg (D.nonneg h) (Nat.cast_nonneg _)
    · exact le_rfl
  · exact le_rfl

variable [Nonempty B]

theorem contribution_all (x : α) : D.contribution (fun _ => True) x = D.original x := by
  simp only [contribution, ↓reduceIte]
  rw [Finset.sum_comm]
  have h (b : B) : (∑ a, if D.draw a b = x then D.weight a / Fintype.card B else 0) =
      D.original x / Fintype.card B := by
    rw [← D.fixed b x, Support.mass, Finset.sum_div]
    simp only [ite_div, zero_div]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Exact decomposition at each marked point, including under selection
on events which are correlated with the paired draws. -/
theorem contribution_split (good : H → Prop) (x : α) :
    D.contribution good x + D.contribution (fun h => ¬good h) x = D.original x := by
  rw [← D.contribution_all x, contribution, contribution, contribution, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hh : good h <;> simp [hh]

theorem contribution_le (good : H → Prop) (x : α) :
    D.contribution good x ≤ D.original x :=
  (le_add_of_nonneg_right (D.contribution_nonneg (fun h => ¬good h) x)).trans
    (D.contribution_split good x).le

/-- Summing over all marked points recovers the probability of the event
on histories, even when many pairs and masks lead to the same point. -/
theorem sum_contribution [Fintype S] (good : H → Prop) :
    (∑ x : S, D.contribution good x.1) = Support.mass D.weight good := by
  have hsingle (h : H) (b : B) :
      (∑ x : S, if D.draw h b = x.1 then D.weight h / Fintype.card B else 0) =
      D.weight h / Fintype.card B := by
    rw [Finset.sum_eq_single (⟨D.draw h b, D.mem h b⟩ : S)]
    · simp
    · exact fun x _ hx => ite_eq_right (fun e => hx (Subtype.ext e.symm))
    · simp
  unfold contribution Support.mass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hg : good h
  · simp only [ite_eq_left hg]
    rw [Finset.sum_comm]
    simp_rw [hsingle]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · simp [hg]

theorem sum_original [Fintype S] :
    (∑ x : S, D.original x.1) = ∑ h, D.weight h := by
  simpa only [contribution_all, Support.mass, ↓reduceIte] using
    D.sum_contribution (fun _ => True)

theorem total_le (hS : S.Finite) : ∑ h, D.weight h ≤ 1 := by
  let := hS.fintype
  rw [← D.sum_original]
  refine (Finset.sum_le_sum fun (x : S) _ => D.dominated x.1).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card,
    ← mul_div_assoc, mul_one]
  exact div_self_le_one _

/-- The precise rational subprobability law required by Selmer.Trials. -/
def law (hS : S.Finite) : Trials.Law H :=
  ⟨D.weight, D.nonneg, D.total_le hS⟩

theorem law_mass (hS : S.Finite) (P : H → Prop) :
    (D.law hS).mass P = Support.mass D.weight P := rfl

end PreBits
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.PreBits.contribution_split
#print axioms ECPoints.Conductor.HaarFinite.PreBits.sum_contribution
#print axioms ECPoints.Conductor.HaarFinite.PreBits.total_le
#print axioms ECPoints.Conductor.HaarFinite.PreBits.law_mass
