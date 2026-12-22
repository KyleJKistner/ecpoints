import Bridge.PowerTrialUniform

/-!
# A finite union of target failures on the uniform right-hand tuple
-/
noncomputable section
set_option autoImplicit false

namespace ECPoints.Exclusion.Pair.Row
open ECPoints.PowerLocal.Conditioning
open scoped Classical

theorem failures {A I : Type} [Fintype A] [Fintype I] (P : A → Prop)
    (test : I → A → Prop) (u : I → ℝ) (hit : ∀ x, P x → ∃ i, test i x)
    (per : ∀ i, prob (test i) ≤ u i) :
    prob P ≤ ∑ i, u i := by
  have h := (law A).cover Finset.univ (A := P) test (fun x hx => by
    obtain ⟨i,hi⟩ := hit x hx
    exact ⟨i,Finset.mem_univ _,hi⟩)
  have t := (Rat.cast_le (K := ℝ)).mpr h
  simp only [Rat.cast_sum,real_mass] at t
  exact t.trans (Finset.sum_le_sum fun i _ => per i)

end ECPoints.Exclusion.Pair.Row

#print axioms ECPoints.Exclusion.Pair.Row.failures
