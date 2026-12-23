import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Int.Basic

/-!
# Faithfully extending integral matrices to the character field

The algebra of geometric endomorphisms can live in a higher universe
than the coefficient field. Flatness is only needed over the integers.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace QADuality.ScalarMatrix
open scoped TensorProduct
variable {B : Type*} [Ring B] {n : Type} [Fintype n] [DecidableEq n]
    (f : B →ₐ[ℤ] Matrix n n ℤ) (k : Type) [Field k]

def extendInt : k ⊗[ℤ] B →ₐ[ℤ] Matrix n n k :=
  (matrixEquivTensor n ℤ k).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℤ k) f)

theorem extendInt_tmul (c : k) (b : B) :
    extendInt f k (c ⊗ₜ[ℤ] b) = c • (f b).map (algebraMap ℤ k) := rfl

def extend : k ⊗[ℤ] B →ₐ[k] Matrix n n k where
  toRingHom := (extendInt f k).toRingHom
  commutes' c := by
    change extendInt f k (c ⊗ₜ[ℤ] 1) = _
    rw [extendInt_tmul,map_one,Matrix.map_one,Algebra.algebraMap_eq_smul_one] <;> simp

theorem extend_tmul (c : k) (b : B) :
    extend f k (c ⊗ₜ[ℤ] b) = c • (f b).map (algebraMap ℤ k) := rfl

theorem injective [CharZero k] (hf : Function.Injective f) :
    Function.Injective (extend f k) := by
  intro x y e
  apply Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf (M := k)
  exact (matrixEquivTensor n ℤ k).symm.injective e

theorem in_range (b : B) :
    (f b).map (algebraMap ℤ k) ∈ (extend f k).range := by
  exact ⟨1 ⊗ₜ[ℤ] b,one_smul k ((f b).map (algebraMap ℤ k))⟩

theorem span {S : Set (Matrix n n k)}
    (h : ∀ x ∈ S, ∃ b : B, x = (f b).map (algebraMap ℤ k)) :
    Submodule.span k S ≤ (extend f k).range.toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro x hx
  obtain ⟨b,rfl⟩ := h x hx
  exact in_range f k b

end QADuality.ScalarMatrix
#print axioms QADuality.ScalarMatrix.extend
#print axioms QADuality.ScalarMatrix.injective
#print axioms QADuality.ScalarMatrix.span
