import MRField.Release.ScoutIntegral
import MRField.Release.ScoutFrame
import MRField.Release.QADualityScalarMatrix

/-!
# Integral and rational matrices for the very same endomorphisms

Use a marking of the periods. Its rational matrices agree with the
scalar images of the integral ones. In particular the span conclusion
of the one-prime theorem lands inside a faithful algebra representation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6800
namespace QADuality.Periods
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.Transcendence AGp
open MRScout MRScout.Abelian
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {k : Type} [Field k] [Algebra k ℂ] (A : SAV.AbVar k)
local notation "B" => CategoryTheory.End (group A)
local notation "s" => Sp.pt (algebraMap k ℂ)
local notation "Λ" => AGp.lattice (group A) s

def onPeriods : B →+* Module.End ℤ Λ where
  toFun f := AGp.Hom.dZ f s
  map_zero' := (dZHom (group A) (group A) s).map_zero
  map_add' f g := (dZHom (group A) (group A) s).map_add f g
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (AGp.Hom.dZ (𝟙 (group A)) s v).val = v.val
    rw [dZ_val,d_id]
    rfl
  map_mul' f g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (AGp.Hom.dZ (g ≫ f) s v).val =
      (AGp.Hom.dZ f s (AGp.Hom.dZ g s v)).val
    rw [dZ_val,dZ_val,dZ_val,d_comp]
    rfl

theorem faithful : Function.Injective (onPeriods A) := (abVar A).dZ_injective s

variable {n : Type} [DecidableEq n] [Fintype n]
    (m : (group A).Mark (Sp.pt (algebraMap k ℂ)) n) (hi : m.Integral)

def matrixHom : B →+* Matrix n n ℤ :=
  LinearMap.toMatrixAlgEquiv'.toRingEquiv.toRingHom.comp
    (((m.int hi).symm.conjAlgEquiv ℤ).toRingEquiv.toRingHom.comp (onPeriods A))

local instance (priority := high) : Algebra ℤ (CategoryTheory.End (group A)) :=
  Ring.toIntAlgebra _

def matrix : B →ₐ[ℤ] Matrix n n ℤ where
  toRingHom := matrixHom A m hi
  commutes' z := DFunLike.congr_fun
    (Subsingleton.elim ((matrixHom A m hi).comp (algebraMap ℤ B)) (algebraMap ℤ _)) z

theorem injective : Function.Injective (matrix A m hi) := by
  exact LinearMap.toMatrixAlgEquiv'.injective.comp
    (((m.int hi).symm.conjAlgEquiv ℤ).injective.comp (faithful A))

theorem action (f : B) (v : n → ℤ) :
    m.int hi (matrix A m hi f *ᵥ v) = AGp.Hom.dZ f s (m.int hi v) := by
  change m.int hi (Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv'
    (((m.int hi).symm.conjAlgEquiv ℤ) (onPeriods A f))) v) = _
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  exact (m.int hi).apply_symm_apply _

theorem comparison (f : B) {R : Matrix n n ℚ}
    (hr : m.Rep m (AGp.Hom.d f s) R) :
    R = (matrix A m hi f).map (algebraMap ℤ ℚ) := by
  have eq (v : n → ℤ) :
      (m.rat (fun i => (v i : ℚ))).val = (m.int hi v).val := by
    rw [m.rat_apply,m.int_apply]
    simp
  have hv (v : n → ℤ) :
      R *ᵥ (fun i => (v i : ℚ)) = fun i => ((matrix A m hi f *ᵥ v) i : ℚ) := by
    apply m.rat.injective
    apply Subtype.ext
    rw [← hr.rat,eq,eq,action,dZ_val]
  apply Matrix.ext_of_mulVec_single
  intro i
  have e := hv (Pi.single i 1)
  have h : (fun j => (((Pi.single i 1 : n → ℤ) j) : ℚ)) = (Pi.single i 1 : n → ℚ) := by
    funext j
    simp [Pi.single_apply]
  rw [h,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at e
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one,e]
  funext j
  simp

variable (F : Type) [Field F] [CharZero F]

theorem mapped (f : B) {R : Matrix n n ℚ} (hr : m.Rep m (AGp.Hom.d f s) R) :
    R.map (algebraMap ℚ F) = (matrix A m hi f).map (algebraMap ℤ F) := by
  rw [comparison A m hi f hr]
  ext i j
  simp

theorem faithful_extend : Function.Injective (ScalarMatrix.extend (matrix A m hi) F) :=
  ScalarMatrix.injective _ _ (injective A m hi)

end QADuality.Periods
#print axioms QADuality.Periods.matrix
#print axioms QADuality.Periods.action
#print axioms QADuality.Periods.mapped
#print axioms QADuality.Periods.faithful_extend
