import MRField.RareReport

/-! # After rejecting rare configurations one large conditional product remains -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I D Ω : Type} {X : I → Type} (f : ∀ i, X i → D) (δ : ℝ)
variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [Finite D]
    {P : (∀ i, X i) → Prop} {ρ η ε : ℝ}

theorem retain_prob {P Q : Ω → Prop} [Fintype Ω] (h : ε + η < prob P) (hq : prob Q ≤ η) :
    ε < prob (fun z => P z ∧ ¬ Q z) := by
  have hu : prob P ≤ prob (fun z => P z ∧ ¬ Q z) + prob Q := by
    unfold prob
    rw [← expect_add_distrib]
    apply expect_le_expect
    intro x _
    by_cases hp : P x <;> by_cases ht : Q x <;> simp [hp,ht]
  by_contra! h₀
  exact h.not_ge (hu.trans (add_le_add h₀ hq))

theorem retain (hr : 0 < ρ) (hn : 0 ≤ η) (hδ : 0 ≤ δ) (hc : (Nat.card D : ℝ)*δ ≤ ρ*η)
    (hp : ε + η < prob P) (s : I → Prop) (he : 0 ≤ ε) :
    ∃ y : Record (reportCell f δ s), ∃ z₀ : ∀ i, Cell (reportCell f δ s) y i,
      let draw := forget (reportCell f δ s) y
      P (draw z₀) ∧ ((thinSlots f δ (draw z₀)).card : ℝ) ≤ ρ*Fintype.card I ∧
        ε < prob (fun z => P (draw z)) := by
  let Q (z : ∀ i, X i) := ρ*Fintype.card I < ((thinSlots f δ z).card : ℝ)
  have ht : ε < prob (fun z => P z ∧ ¬ Q z) :=
    retain_prob hp (thin_prob f δ hr hn hδ hc)
  have hd : Dense ε (fun z => P z ∧ ¬ Q z) := by
    rw [uniform,lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at ht
    rw [Dense,Nat.card_eq_fintype_card (α := ∀ i, X i)]
    exact ht
  obtain ⟨y,h⟩ := hd.condition (reportCell f δ s)
  obtain ⟨z,hz,hl⟩ := h.nonempty he
  exact ⟨y,z,hz,le_of_not_gt hl,(h.prob_lt he).trans_le (prob_mono (fun _ hx => hx.1))⟩

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.retain
