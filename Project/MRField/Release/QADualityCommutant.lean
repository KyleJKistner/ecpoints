import MRField.Release.QADualityScalarMatrix

/-!
# Extending the commutant by scalars

Extract each coefficient of a commuting matrix in a finite field
basis. It commutes already over the ground field, so the isogeny
statement there lifts the coefficient. Reassemble the lifts in the
same integral endomorphism algebra after extending scalars.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000
namespace QADuality.Extension
open scoped Classical TensorProduct
variable {k F J n : Type} [Field k] [Field F] [Algebra k F]
    (b : Module.Basis J k F) [Fintype n]
local notation "ι" => algebraMap k F

def component (A : Matrix n n F) (i : J) : Matrix n n k :=
  Matrix.of fun s t => b.coord i (A s t)

theorem component_commute (A : Matrix n n F) (R : Matrix n n k)
    (h : Commute A (R.map ι)) (i : J) :
    Commute (component b A i) R := by
  apply Matrix.ext
  intro s t
  have eq := congrArg (b.coord i) (congrFun (congrFun h.eq s) t)
  have left (a : F) (r : k) : b.coord i (a * ι r) = b.coord i a * r := by
    rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have right (r : k) (a : F) : b.coord i (ι r * a) = r * b.coord i a := by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  simp only [Matrix.mul_apply,Matrix.map_apply,map_sum,left,right] at eq
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact eq

theorem reconstruct [Fintype J] (A : Matrix n n F) :
    (∑ i, b i • (component b A i).map ι) = A := by
  ext s t
  rw [Matrix.sum_apply,← b.sum_repr (A s t)] -- expand the target entry
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,mul_comm,Algebra.smul_def]
  rfl

variable [DecidableEq n] {B : Type*} [Ring B] (f : B →ₐ[ℤ] Matrix n n ℤ)
local notation "S" => ScalarMatrix.extend f F
local notation "R₀" => ScalarMatrix.extend f k

variable (F) in
theorem scalar_image (x : k ⊗[ℤ] B) : ((R₀ x).map ι) ∈ (S).range.toSubmodule := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    have eq : (R₀ (x+y)).map ι = (R₀ x).map ι + (R₀ y).map ι := by
      ext s t
      simp
    rw [eq]
    exact Submodule.add_mem _ hx hy
  | tmul a x =>
    refine ⟨ι a ⊗ₜ[ℤ] x,?_⟩
    change S (ι a ⊗ₜ[ℤ] x) = _
    rw [ScalarMatrix.extend_tmul,ScalarMatrix.extend_tmul]
    ext s t
    simp [smul_eq_mul,algebraMap_int_eq]

include b in
theorem extend_commutant [Fintype J] {G : Type} (ρ : G → Matrix n n k)
    (iso : ∀ A : Matrix n n k, (∀ g, Commute A (ρ g)) → A ∈ (R₀).range.toSubmodule)
    (A : Matrix n n F) (h : ∀ g, Commute A ((ρ g).map ι)) : A ∈ (S).range.toSubmodule := by
  rw [← reconstruct b A]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  obtain ⟨x,hx⟩ := iso (component b A i) (fun g => component_commute b A (ρ g) (h g) i)
  change R₀ x = component b A i at hx
  rw [← hx]
  exact scalar_image F f x

end QADuality.Extension
#print axioms QADuality.Extension.component_commute
#print axioms QADuality.Extension.reconstruct
#print axioms QADuality.Extension.scalar_image
#print axioms QADuality.Extension.extend_commutant

