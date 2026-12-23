import MRField.Release.QADualityMatrix

/-!
# Integral arithmetic of transpose adjoints on cyclic copies
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace QADuality.Copies
variable {B : Type*} {V : Type*} {I : Type} [Ring B] [AddCommGroup V] [Fintype I] [DecidableEq I]
    [Module ℝ V] {a : B →+* AddMonoid.End V}
    {P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {F G U W : Matrix I I B}

private def atVec (a : B →+* AddMonoid.End V) (v : V) : B →+ V where
  toFun b := a b v
  map_zero' := by rw [map_zero]; rfl
  map_add' b c := by rw [map_add]; rfl

omit [Fintype I] [DecidableEq I] in
theorem Adj.add (h : Adj a P F G) (t : Adj a P U W) : Adj a P (F+U) (G+W) := by
  intro i j v w
  change P (atVec a v (F i j + U i j)) w = P v (atVec a w (G j i + W j i))
  rw [map_add,map_add,map_add,LinearMap.add_apply,map_add]
  exact congrArg₂ (· + ·) (h i j v w) (t i j v w)

omit [Fintype I] [DecidableEq I] in
theorem Adj.neg (h : Adj a P F G) : Adj a P (-F) (-G) := by
  intro i j v w
  change P (atVec a v (-F i j)) w = P v (atVec a w (-G j i))
  simp only [map_neg,LinearMap.neg_apply]
  exact congrArg Neg.neg (h i j v w)

omit [DecidableEq I] in
theorem Adj.mul (h : Adj a P F G) (t : Adj a P U W) : Adj a P (F*U) (W*G) := by
  intro i j v w
  change P (atVec a v ((F*U) i j)) w = P v (atVec a w ((W*G) j i))
  simp only [Matrix.mul_apply,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  change P (a (F i k * U k j) v) w = P v (a (W j k * G k i) w)
  rw [map_mul,map_mul]
  exact (h i k (a (U k j) v) w).trans (t k j v (a (G k i) w))

omit [Fintype I] in
theorem adj_row (t : Equiv.Perm I) (f g : B)
    (h : ∀ v w, P (a f v) w = P v (a g w)) :
    Adj a P (row t f) (row t.symm g) := by
  intro i j v w
  change P (a (if j = t i then f else 0) v) w =
    P v (a (if i = t.symm j then g else 0) w)
  by_cases he : j = t i
  · rw [ite_eq_left he,ite_eq_left (by rw [he,t.symm_apply_apply])]
    exact h v w
  · rw [ite_eq_right he,ite_eq_right (fun e => he (by rw [e,t.apply_symm_apply])),map_zero]
    change P 0 w = P v 0
    simp

end QADuality.Copies
#print axioms QADuality.Copies.Adj.mul
#print axioms QADuality.Copies.adj_row
