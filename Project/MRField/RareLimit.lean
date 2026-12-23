import MRField.RareSave

/-! # A numerical tail bound on the retained cells rules out excess mass -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I D Ω : Type} {X : I → Type} (f : ∀ i, X i → D) (δ : ℝ)
variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [Finite D]
    {P : (∀ i, X i) → Prop} {ρ η C : ℝ}

theorem bounded_products (hr : 0 < ρ) (hn : 0 ≤ η) (hδ : 0 ≤ δ) (hc : (Nat.card D : ℝ)*δ ≤ ρ*η)
    (s : I → Prop) (he : 0 ≤ C) (r : ℕ)
    (hb : ∀ y : Record (reportCell f δ s), ∀ z₀ : ∀ i, Cell (reportCell f δ s) y i,
      let draw := forget (reportCell f δ s) y
      P (draw z₀) → ((thinSlots f δ (draw z₀)).card : ℝ) ≤ ρ*Fintype.card I →
        prob (fun z => P (draw z)) * ((r:ℝ)+1) ≤ C) :
    ¬ Dense (C / ((r:ℝ)+1) + η) P := by
  intro h
  have hr' : 0 < (r:ℝ)+1 := by positivity
  have hn' := div_nonneg he hr'.le
  obtain ⟨y,z,hz,hz',h'⟩ := retain f δ hr hn hδ hc
    (h.prob_lt (add_nonneg hn' hn)) s hn'
  exact ((div_lt_iff₀ hr').mp h').not_ge (hb y z hz hz')

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.bounded_products
