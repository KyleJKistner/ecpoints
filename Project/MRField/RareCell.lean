import MRField.SingleFibre

/-! # Only a small proportion of coordinates can land in small cells -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I D Ω : Type} {X : I → Type} (f : ∀ i, X i → D) (δ : ℝ)

def recordMass (g : Ω → D) (d : D) : ℝ :=
  (Nat.card {w // g w = d} : ℝ) / Nat.card Ω

def scarceCell (g : Ω → D) (δ : ℝ) (w : Ω) := recordMass g (g w) < δ

theorem rare_bound [Fintype Ω] [Finite D] (g : Ω → D) (hδ : 0 ≤ δ) :
    prob (scarceCell g δ) ≤ (Nat.card D : ℝ)*δ := by
  let _ := Fintype.ofFinite D
  let E (d : D) (w : Ω) := g w = d ∧ recordMass g d < δ
  apply (union E _ (fun w hw => ⟨g w,rfl,hw⟩)).trans
  have h (d : D) : prob (E d) ≤ δ := by
    by_cases hd : recordMass g d < δ
    · apply (prob_mono (Q := fun w => g w = d) (fun w hw => hw.1)).trans
      rw [uniform,← Nat.card_eq_fintype_card]
      exact hd.le
    simpa [prob,E,hd] using hδ
  simpa only [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card] using
    (sum_le_sum (s := univ) (fun d _ => h d))

variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [Finite D]

def thinSlots (z : ∀ i, X i) : Finset I :=
  univ.filter (fun i => scarceCell (f i) δ (z i))

theorem thin_expect (hδ : 0 ≤ δ) :
    (𝔼 z, ((thinSlots f δ z).card : ℝ)) ≤ (Fintype.card I : ℝ) * (Nat.card D * δ) := by
  have he (z : ∀ i, X i) : ((thinSlots f δ z).card : ℝ) =
      ∑ i, if scarceCell (f i) δ (z i) then (1:ℝ) else 0 := by
    rw [sum_boole]; rfl
  simp only [he,expect_sum_comm]
  have h (i : I) : prob (fun z : ∀ i, X i => scarceCell (f i) δ (z i)) ≤ (Nat.card D : ℝ) * δ := by
    rw [prob_coord]
    exact rare_bound δ _ hδ
  simpa only [prob,sum_const,nsmul_eq_mul,card_univ] using
    (sum_le_sum (s := univ) (fun i _ => h i))

theorem thin_prob {ρ η : ℝ} (hr : 0 < ρ) (hn : 0 ≤ η) (hδ : 0 ≤ δ)
    (hc : (Nat.card D : ℝ)*δ ≤ ρ*η) :
    prob (fun z => ρ*Fintype.card I < ((thinSlots f δ z).card : ℝ)) ≤ η := by
  by_cases hm : 0 < (Fintype.card I : ℝ)
  · apply le_of_mul_le_mul_left _ (mul_pos hr hm)
    rw [prob,mul_expect]
    refine le_trans (b := 𝔼 z, ((thinSlots f δ z).card : ℝ)) ?_ ?_
    · apply expect_le_expect
      intro z _
      split
      next h => simpa only [mul_one] using h.le
      simp
    rw [mul_comm ρ,mul_assoc]
    exact (thin_expect f δ hδ).trans (mul_le_mul_of_nonneg_left hc hm.le)
  have he : Fintype.card I = 0 := by exact Nat.eq_zero_of_not_pos (fun h => hm (Nat.cast_pos.mpr h))
  have h (z : ∀ i, X i) : (thinSlots f δ z).card = 0 :=
    Nat.eq_zero_of_le_zero ((card_le_univ _).trans he.le)
  simpa [prob,he,h] using hn

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.thin_prob
