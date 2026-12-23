import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Recover the action on a vector from the contragredient matrix -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace MRGeometry
open Matrix Module OAI.NumberTheory.Transcendence.Groups
variable {R V n : Type} [Field R] [AddCommGroup V] [Module R V] [DecidableEq n] [Fintype n]

def pullMatrix (b : Basis n R (Dual R V)) (T : V ≃ₗ[R] V) : GL n R :=
  (Matrix.GeneralLinearGroup.toLin' b).symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv T.dualMap)

theorem evaluate (b : Basis n R (Dual R V)) (T : V ≃ₗ[R] V) (v : V) :
    (fun i => b i (T v)) = (pullMatrix b T).valᵀ *ᵥ (fun i => b i v) := by
  funext i
  let U := pullMatrix b T
  have h : (T.dualMap (b i)) = ((Matrix.GeneralLinearGroup.toLin' b) U).toLinearEquiv (b i) := by
    dsimp only [U,pullMatrix]
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [← LinearEquiv.dualMap_apply, h, Matrix.GeneralLinearGroup.toLin'_apply, Basis.repr_self,
    Finsupp.single_eq_pi_single,Matrix.mulVec_single_one,Fintype.linearCombination_apply]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mulVec,dotProduct,
    transpose_apply,col_apply]
  rfl

theorem evaluate_dual (b : Basis n R (Dual R V)) (T : V ≃ₗ[R] V)
    (M : GL n R) (h : pullMatrix b T = M⁻¹) (v : V) :
    (fun i => b i (T v)) = (glDual M).val *ᵥ (fun i => b i v) := by
  rw [evaluate b T,h,glDual_val]

end MRGeometry
#print axioms MRGeometry.evaluate
#print axioms MRGeometry.evaluate_dual
