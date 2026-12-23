import MRField.ZetaUniform
import MRField.ZetaPlaces

/-!
# Uniform degree-one prime ideal theorem

The estimate uses only the degree, the discriminant and the location
of the zeros of the completed function.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.ZetaPrime
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
open NumberField Filter
open scoped Topology
variable (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]

open Real

theorem powers_error {t : ℝ} (ht : 0 ≤ t) :
    |exp (-t)*theta K t - exp (-t)*psi K t| ≤ scale K * exp (-t/4) * (1+t) := by
  have hd := d_pos K
  have hs := scale_pos K
  rw [← single_eq,← mul_sub,abs_mul,abs_of_pos (exp_pos _),abs_sub_comm]
  calc
    _ ≤ exp (-t) * (exp (t/2) * (d K*t)) := mul_le_mul_of_nonneg_left (higher K ht) (exp_pos _).le
    _ = d K * exp (-t + t/2) * t := by rw [exp_add]; ring
    _ ≤ scale K * exp (-t/4) * (1+t) := by
      have := (scale_bounds K).2.1
      gcongr <;> linarith

theorem uniform_theta :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Type) [Field L] [NumberField L] [NumberField.IsTotallyComplex L],
      OnLine L → ∀ t : ℝ, 1 ≤ t →
        |exp (-t) * theta L t - 1| ≤ C * scale L * exp (-t/8) := by
  obtain ⟨B,hB,h⟩ := uniform_psi
  refine ⟨8 * (1+B), by positivity, fun L _ _ _ hL t ht => ?_⟩
  have h₀ : 0 ≤ t := by linarith
  have hs := scale_pos L
  apply (abs_sub_le _ (exp (-t) * psi L t) _).trans
  apply (add_le_add (powers_error L h₀) (h L hL t ht)).trans
  calc
    _ = (1+B) * scale L * exp (-t/4) * (1+t) := by ring
    _ ≤ (1+B) * scale L * exp (-t/4) * (8 * exp (t/8)) := by
      gcongr
      linarith [Real.add_one_le_exp (t/8)]
    _ = _ := by
      rw [show -t / 8 = -t/4 + t/8 by ring,exp_add]
      ring

end MRField.ZetaPrime
#print axioms MRField.ZetaPrime.uniform_theta
