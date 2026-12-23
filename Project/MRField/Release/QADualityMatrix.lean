import MRField.Release.QADualityAnisotropic
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Detecting the adjoint on the cyclic copies

We use matrices over an endomorphism ring. On Lie vectors the direct
sum of the given real forms is positive after composition with the
complex structure. On geometric points no scalar field is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
namespace QADuality.Copies

variable {B : Type*} {V : Type*} {I : Type} [Ring B] [AddCommGroup V] [Fintype I] [DecidableEq I]
    (a : B →+* AddMonoid.End V)

private def eval (v : V) : AddMonoid.End V →+ V := ⟨⟨fun f => f v,rfl⟩,fun _ _ => rfl⟩

def action (I : Type) [Fintype I] [DecidableEq I] :
    Matrix I I B →+* AddMonoid.End (I → V) where
  toFun F :=
    { toFun v i := ∑ j, a (F i j) (v j)
      map_zero' := by ext i; simp
      map_add' v w := by ext i; simp [Finset.sum_add_distrib] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro v
    funext i
    change ∑ j, a ((0 : Matrix I I B) i j) (v j) = 0
    simp
  map_one' := by
    apply AddMonoidHom.ext
    intro v
    funext i
    change ∑ j, a ((1 : Matrix I I B) i j) (v j) = v i
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj
      simp [Ne.symm hj]
  map_add' F G := by
    apply AddMonoidHom.ext
    intro v
    funext i
    change ∑ j, a ((F+G) i j) (v j) = (∑ j, a (F i j) (v j)) + ∑ j, a (G i j) (v j)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change eval (v j) (a (F i j + G i j)) = _
    rw [map_add,map_add]
    rfl
  map_mul' F G := by
    apply AddMonoidHom.ext
    intro v
    funext i
    change ∑ j, a ((F*G) i j) (v j) = ∑ k, a (F i k) (∑ j, a (G k j) (v j))
    simp only [Matrix.mul_apply,map_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change eval (v j) (∑ k, a (F i k * G k j)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    rfl

theorem apply_action (F : Matrix I I B) (v : I → V) (i : I) :
    action a I F v i = ∑ j, a (F i j) (v j) := rfl

theorem faithful (ha : Function.Injective a) : Function.Injective (action a I) := by
  intro F G eq
  ext i j
  apply ha
  apply AddMonoidHom.ext
  intro v
  have h := congrFun (DFunLike.congr_fun eq (Pi.single j v)) i
  rw [apply_action,apply_action,Fintype.sum_eq_single j,Fintype.sum_eq_single j] at h
  · rw [Pi.single_eq_same] at h; exact h
  all_goals intro k hk; simp [Pi.single_eq_of_ne hk]

def row (t : I → I) (b : B) : Matrix I I B :=
  Matrix.of (fun i j => if j = t i then b else 0)

theorem action_row (t : I → I) (b : B) (v : I → V) (i : I) :
    action a I (row t b) v i = a b (v (t i)) := by
  rw [apply_action,Fintype.sum_eq_single (t i)]
  · simp [row]
  intro j hj
  simp [row,hj]

variable [Module ℝ V] (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : AddMonoid.End V)

def Adj (F G : Matrix I I B) : Prop :=
  ∀ i j v w, P (a (F i j) v) w = P v (a (G j i) w)

theorem form (F G : Matrix I I B) (h : Adj a P F G) (v w : I → V) :
    ∑ i, P (action a I F v i) (w i) = ∑ j, P (v j) (action a I G w j) := by
  simp only [apply_action,map_sum,LinearMap.sum_apply,h _ _ _ _]
  exact Finset.sum_comm

theorem detects_vectors (pos : ∀ x, x ≠ 0 → 0 < P x (J x))
    (lin : ∀ b x, a b (J x) = J (a b x)) (F G : Matrix I I B)
    (h : Adj a P F G) (v : I → V) (e : action a I G (action a I F v) = 0) :
    action a I F v = 0 := by
  let z := action a I F v
  have vanish (i : I) : action a I G (fun j => J (z j)) i = 0 := by
    rw [apply_action]
    simp only [lin,← map_sum]
    exact (congrArg J (congrFun e i)).trans (map_zero _)
  have zero : ∑ i, P (z i) (J (z i)) = 0 := by
    rw [show (∑ i, P (z i) (J (z i))) = _ from form a P F G h v (fun i => J (z i))]
    simp only [vanish,map_zero,Finset.sum_const_zero]
  have nonneg (i : I) (_ : i ∈ Finset.univ) : 0 ≤ P (z i) (J (z i)) := by
    by_cases h0 : z i = 0
    · simp [h0]
    · exact (pos _ h0).le
  funext i
  by_contra hn
  exact (pos (z i) hn).ne' ((Finset.sum_eq_zero_iff_of_nonneg nonneg).mp zero i (Finset.mem_univ _))

theorem detects (ha : Function.Injective a) (pos : ∀ x, x ≠ 0 → 0 < P x (J x))
    (lin : ∀ b x, a b (J x) = J (a b x)) (skew : ∀ v w, P v w = -P w v)
    (F G : Matrix I I B) (h : Adj a P F G) : Aniso.Detects F G := by
  have aux (U W : Matrix I I B) (hw : Adj a P U W)
      (y : Matrix I I B) (hy : W * (U * y) = 0) : U * y = 0 := by
    apply faithful a ha
    rw [map_mul,map_zero]
    apply AddMonoidHom.ext
    intro v
    apply detects_vectors a P J pos lin U W hw (action a I y v)
    have e := congrArg (action a I) hy
    rw [map_mul,map_mul,map_zero] at e
    exact DFunLike.congr_fun e v
  apply Aniso.of_both (aux F G h) (aux G F ?_)
  intro i j v w
  rw [skew,← h j i,← skew]

end QADuality.Copies
#print axioms QADuality.Copies.action
#print axioms QADuality.Copies.faithful
#print axioms QADuality.Copies.detects_vectors
#print axioms QADuality.Copies.detects
