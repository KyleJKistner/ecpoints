import MRField.Release.MRGeometry.Tate

/-! # Spanning by the integral Tate sequences -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7200
namespace MRGeometry
open QADuality
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison
open scoped TensorProduct
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] (p : ℕ) [hp : Fact p.Prime]

theorem into_span (η : M ≃+ N) :
    Submodule.span ℚ_[p] (Set.range (into_tate p η)) = ⊤ := by
  let W := Submodule.span ℚ_[p] (Set.range (into_tate p η))
  rw [eq_top_iff]
  intro x mem
  clear mem
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact W.add_mem hx hy
  | tmul c t =>
    obtain ⟨u,rfl⟩ := (TateProducts.Tate.mapEquiv p η).surjective t
    obtain ⟨v,rfl⟩ := (tate p M).surjective u
    have h : into_tate p η v ∈ W := Submodule.subset_span (Set.mem_range_self v)
    have hx := W.smul_mem c h
    change c • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (TateProducts.Tate.mapEquiv p η) (tate p M v)) ∈ W at hx
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at hx
    exact hx

end MRGeometry
#print axioms MRGeometry.into_span
