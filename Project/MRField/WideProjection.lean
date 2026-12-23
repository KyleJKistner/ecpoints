import MRField.RareReport

/-! # Projecting a bad conditional choice onto its underlying prime -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
  (e : Z → X × Y) (bad : Z → Prop)

def pushed (x : X) := ∃ z, (e z).1 = x ∧ bad z

theorem fst_prob (P : X → Prop) :
    prob (fun x : X × Y => P x.1) = prob P := by
  unfold prob
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun i _ => ?_
  exact Fintype.expect_const (ι := Y) (if P i then 1 else (0 : ℝ))

theorem pushed_bound {δ τ : ℝ} (hg : Injective e) (ht : 0 ≤ τ)
    (hs : δ * Nat.card (X × Y) ≤ (Nat.card Z : ℝ))
    (he : prob (pushed e bad) ≤ δ * τ) : prob bad ≤ τ := by
  apply condition_bound δ e hg (E := fun xy => pushed e bad xy.1)
    (fun z hz => ⟨z,rfl,hz⟩) ht hs
  rwa [fst_prob]

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.pushed_bound
