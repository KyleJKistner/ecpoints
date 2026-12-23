import MRField.SamplingBounds

/-! # Quantitative choice of the mass cutoff independently of the number of tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6700
namespace MRField.Sampling
open MRChecks.Quotas MRScout.Residual.Blocks Ambient Isogeny Orbit Change Experiment
open Module Filter Topology
open scoped Classical
attribute [local instance] vector
variable {k : Type} [Field k] [NumberField k] {V : SAV.AbVar k}
    {p d l : ℕ} [hp : Fact p.Prime] (F₀ : FixedBase V p d l)
    {a b ε δ ρ : ℝ} {J q B c : ℕ} {P : Bounds}

theorem small_weight {r : ℝ} (h : 0 < r) (n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ n * η ≤ r := by
  let η := r / (n+1)
  have he : 0 < η := div_pos h (by positivity)
  refine ⟨η,he,le_trans (mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ n+1 by linarith) he.le) ?_⟩
  exact (mul_div_cancel₀ r (by positivity : (n:ℝ)+1 ≠ 0)).le

variable (V p d l) in
theorem control_cost (hr : 0 < ρ) (he : 0 < ε) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ costCount V p d l * η ≤ ε/8 ∧
      ∀ N : Candidates V p d l, Nat.card (Code V N) * δ ≤ ρ*η := by
  obtain ⟨η,hη,hc⟩ := small_weight (by positivity : 0 < ε/8) (costCount V p d l)
  let _ := Fintype.ofFinite (Candidates V p d l)
  let f (N : Candidates V p d l) := Nat.card (Code V N)
  obtain ⟨δ,hδ,hd⟩ := small_weight (mul_pos hr hη) (Finset.univ.sup f)
  exact ⟨η,δ,hη,hδ,hc,fun N => (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.le_sup (f := f) (Finset.mem_univ N))) hδ.le).trans hd⟩

end MRField.Sampling
#print axioms MRField.Sampling.control_cost
