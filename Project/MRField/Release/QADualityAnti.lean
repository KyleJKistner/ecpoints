import MRField.Release.QADualityInvolution

/-!
# The Rosati anti-involution over the character field

Work with any base change where the rational evaluation is faithful.
For the original number field, a single integral marking gives this
faithfulness by comparison with trace towers.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 6400
namespace QADuality
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open MRField Orbit MRScout MRScout.Abelian MRScout.Lattice
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] [Algebra K ℂ]
    [IsScalarTower k K ℂ] (A : SAV.AbVar k)
    {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => SAV.GK K
local notation "V" => Change.fibre A p a K
local notation "X" => Tors A p a K
local notation "E" => param A p a K
local notation "R" => AddMonoid.End X
local notation "Q" => Fraction.RatRing p R
local notation "ι" => Fraction.lift p R
local notation "F" => Cyclo.L p a
local notation "λ₀" => coefficient A p a K
local notation "κ" => evaluate A p a K
local notation "B" => CategoryTheory.End (group A)

namespace Dagger
variable {A T} (hT : T.Positive)
local notation "Z" => RationalEnd A p a

def adjoint (x : Z) : Z := (exists_on (j := j) hT x).choose

local notation "τ" => adjoint j hT (p := p) (a := a)

theorem spec (x : Z) : Dagger A T j (κ x) (κ (τ x)) :=
  (exists_on (j := j) hT x).choose_spec

theorem scaled (x : Z) (P : Projection A T j (κ x)) :
    ι P.second.e = (ι E)^P.l * κ (τ x) :=
  opposite_scaled hT (spec j hT x) P

variable (faith : Function.Injective (evaluate A p a K))
include faith

theorem characterize {x y : Z} (h : Dagger A T j (κ x) (κ y)) : τ x = y :=
  faith ((spec j hT x).unique hT h)

theorem involutive : Function.Involutive τ :=
  fun x => characterize j hT faith (spec j hT x).symm

theorem map_zero : τ 0 = 0 := by
  apply characterize j hT faith
  rw [_root_.map_zero]
  exact zero

theorem map_one : τ 1 = 1 := by
  apply characterize j hT faith
  rw [_root_.map_one]
  exact one

theorem map_add (x y : Z) : τ (x+y) = τ x + τ y := by
  apply characterize j hT faith
  rw [_root_.map_add,_root_.map_add]
  exact (spec j hT x).add (spec j hT y)

theorem reverse_mul (x y : Z) : τ (x*y) = τ y * τ x := by
  apply characterize j hT faith
  rw [map_mul,map_mul]
  exact (spec j hT x).mul (spec j hT y)

theorem coeff (s : F) : τ (algebraMap F Z s) = algebraMap F Z s := by
  apply characterize j hT faith
  have eq : κ (algebraMap F Z s) = λ₀ s := by
    change κ (TensorProduct.tmul ℤ s (1 : B)) = _
    rw [evaluate_tmul,_root_.map_one,_root_.map_one,mul_one]
  rw [eq]
  exact scalar s

theorem map_scalar (s : F) (x : Z) : τ (s • x) = s • τ x := by
  calc
    _ = τ (algebraMap F Z s * x) := congrArg τ (Algebra.smul_def s x)
    _ = τ x * algebraMap F Z s := by rw [reverse_mul j hT faith,coeff j hT faith]
    _ = algebraMap F Z s * τ x := (Algebra.commutes s (τ x)).symm
    _ = s • τ x := (Algebra.smul_def s (τ x)).symm

/-- The equality of coefficient actions is linear over L. -/
def linear (hf : Function.Injective (evaluate A p a K)) : Z ≃ₗ[F] Z where
  toFun := τ
  invFun := τ
  left_inv := involutive j hT hf
  right_inv := involutive j hT hf
  map_add' := map_add j hT hf
  map_smul' := map_scalar j hT hf

end Dagger
end QADuality
#print axioms QADuality.Dagger.scaled
#print axioms QADuality.Dagger.involutive
#print axioms QADuality.Dagger.reverse_mul
#print axioms QADuality.Dagger.map_scalar
#print axioms QADuality.Dagger.linear
