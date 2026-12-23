-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Expresses
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Matrices of linear automorphisms in a basis -/

open Matrix Module
open OAI.NumberTheory.Transcendence

namespace MumfordTateAbelian

/-- A matrix which expresses the action of an automorphism on a basis is
its matrix in that basis. -/
theorem matrix_eq_of_expresses {R V n : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [DecidableEq n] [Fintype n]
    (e : Basis n R V) (ρ : V ≃ₗ[R] V) (M : GL n R)
    (h : Expresses M.val (fun j => ρ (e j)) e) :
    (Matrix.GeneralLinearGroup.toLin' e).symm (LinearMap.GeneralLinearGroup.ofLinearEquiv ρ) = M := by
  apply (Matrix.GeneralLinearGroup.toLin' e).injective
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  apply e.ext
  intro j
  change ρ (e j) = ((Matrix.GeneralLinearGroup.toLin' e) M).toLinearEquiv (e j)
  rw [Matrix.GeneralLinearGroup.toLin'_apply, Basis.repr_self, Finsupp.single_eq_pi_single,
    Matrix.mulVec_single_one]
  simpa only [Fintype.linearCombination_apply, Matrix.col_apply] using h.eq j

/-- Transporting the linear combinations of a family through a linear map
identifies the resulting matrix in the image basis. -/
theorem matrix_eq_of_expresses_map {R U V n : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [DecidableEq n] [Fintype n] (e : Basis n R V) (ρ : V ≃ₗ[R] V)
    (f : U →ₗ[R] V) (v w : n → U) (M : GL n R) (h : Expresses M.val w v)
    (hv : ∀ j, f (v j) = e j) (hw : ∀ j, f (w j) = ρ (e j)) :
    (Matrix.GeneralLinearGroup.toLin' e).symm (LinearMap.GeneralLinearGroup.ofLinearEquiv ρ) = M :=
  matrix_eq_of_expresses e ρ M ((h.map f).congr hw hv)

end MumfordTateAbelian
