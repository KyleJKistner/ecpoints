import Bridge.CommonHistoryInduce

/-!
# Marked count errors by averaging individual mode errors
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.FrobeniusAverage
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic


variable {G U C : Type*} [Group G] [Fintype U] [Group C]
    {I : Type*} (s : Finset I) (fr : I → G)
    (H : Subgroup G) (rep : U → G) (ψ : H →* C) (R : C → Prop)

def event (j : I × U) : Prop :=
  ∃ h : (rep j.2)⁻¹ * fr j.1 * rep j.2 ∈ H, R (ψ ⟨_,h⟩)

def marks : Finset (I × U) :=
  (s ×ˢ univ).filter (event fr H rep ψ R)

theorem mem_marks (i : I) (u : U) :
    (i,u) ∈ marks s fr H rep ψ R ↔ i ∈ s ∧
      ∃ h : (rep u)⁻¹ * fr i * rep u ∈ H, R (ψ ⟨_,h⟩) := by
  simp [marks,event]

variable {A : Type*} [Fintype A] (w : A → C → ℂ)
    (hw : ∀ x, ∑ a, w a x = if R x then (Nat.card A:ℂ) else 0)

include hw in
theorem marked_sum :
    ∑ a : A, ∑ i ∈ s, marked H rep ψ (w a) (fr i) =
      (Nat.card A:ℂ) * (marks s fr H rep ψ R).card := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ s ×ˢ (univ:Finset U),
        if event fr H rep ψ R j then (Nat.card A:ℂ) else 0 := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i _
      unfold marked
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hx : (rep u)⁻¹ * fr i * rep u ∈ H
      · simp [event,extend,hx,hw]
      · simp [event,extend,hx]
    _ = _ := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
      rfl

variable [Fintype C]
omit [Group C] in
include hw in
theorem mean_sum :
    ∑ a : A, mean (w a) = (Nat.card A:ℂ) * portionOf R := by
  simp only [mean,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [hw]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm,mul_div_assoc]
  simp [portionOf,Nat.card_eq_fintype_card,Fintype.card_subtype]

include hw in
/-- Errors are averaged over modes. There is no loss from the number
of labels, even when the arithmetic image is a proper subgroup. -/
theorem average [Nonempty A] {μ e : ℝ}
    (h : ∀ a, ‖∑ i ∈ s, marked H rep ψ (w a) (fr i) - μ * mean (w a)‖ ≤ e) :
    |((marks s fr H rep ψ R).card:ℝ) - μ * portionOf R| ≤ e := by
  let z (a : A) := ∑ i ∈ s, marked H rep ψ (w a) (fr i) - μ * mean (w a)
  have he : ‖∑ a, z a‖ ≤ (Nat.card A:ℝ) * e := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => h a).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  have eq : (∑ a, z a) = ((Nat.card A:ℝ):ℂ) *
      ((((marks s fr H rep ψ R).card:ℝ) - μ * portionOf R):ℝ) := by
    dsimp only [z]
    rw [Finset.sum_sub_distrib,marked_sum s fr H rep ψ R w hw,
      ← Finset.mul_sum,mean_sum R w hw]
    push_cast
    ring
  rw [eq,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,Nat.abs_cast] at he
  exact le_of_mul_le_mul_left he (by exact_mod_cast Nat.card_pos)

#print axioms average

end ECPoints.Conductor.HaarFinite.FrobeniusAverage
