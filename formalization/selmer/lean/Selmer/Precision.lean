import Selmer.Switch
import Selmer.MatrixWitness

/-!
# The order condition in (5) and a test of its necessity

A two-dimensional example with two signed parameters shows why the basis
comparison must stop at the congruence when the error is one order lower.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Precision
open Matrix DualNumber TrivSqZeroExt
open scoped Selmer.Pairing
variable {R ι : Type*} [CommRing R]

/-- In the jth step set n = j-1. -/
theorem killed {J : Ideal R} {n : ℕ} (h : J ^ (n+1) = ⊥)
    {m : Ideal R[ε]} (old : ∀ r ∈ m, r.fst ∈ J) {H : Matrix ι ι R}
    (order : ∀ i j, H i j ∈ J ^ n) :
    ∀ r ∈ m, ∀ i j, r.fst * H i j = 0 := by
  intro r hr i j
  have he := Ideal.mul_mem_mul (old r hr) (order i j)
  rw [← pow_succ', h] at he
  exact Ideal.mem_bot.mp he

theorem monomials {J : Ideal R} {n : ℕ} {α : Type*}
    (s : Finset (Finset α)) (degree : ∀ v ∈ s, v.card = n)
    (x : α → R) (hx : ∀ i, x i ∈ J) (b : Finset α → R) :
    (∑ v ∈ s, b v * ∏ i ∈ v, x i) ∈ J ^ n := by
  classical
  have p (v : Finset α) : (∏ i ∈ v, x i) ∈ J ^ v.card := by
    induction v using Finset.induction_on with
    | empty => simp
    | @insert a v hv ih =>
      rw [Finset.prod_insert hv, Finset.card_insert_of_not_mem hv, pow_succ']
      exact Ideal.mul_mem_mul (hx a) ih
  exact (J ^ n).sum_mem fun v hv =>
    Ideal.mul_mem_left _ _ (by rw [← degree v hv]; exact p v)


namespace Example
open MatrixWitness

/-- The two signed parameters are u and ε. Change only the second
basis vector, multiplying it by the unit 1+u. -/
def V₀ : Matrix Bool Bool MatrixWitness.R :=
  Pairing.deform 1 (Matrix.diagonal (fun i => if i then 1 else 0))

def V := Pairing.deform V₀ 0
def X : Matrix Bool Bool MatrixWitness.R := Matrix.of fun i j => if i = j then 0 else 1

theorem unit : IsUnit V := by
  have hu : IsUnit V₀ := Pairing.change_isUnit _
  let U := Normalize.inverse hu
  refine ⟨⟨V, Pairing.deform U 0, ?_, ?_⟩, rfl⟩ <;> simp [V, U, Pairing.deform_mul]

theorem reduced : V.map (fun a => a.fst.fst) = 1 := rfl

theorem inner : V₀ᴴ * X * V₀ = H := by
  have hV : V₀ = Matrix.diagonal (fun i => if i then 1+u else 1) := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> apply TrivSqZeroExt.ext <;> simp [V₀, u, Matrix.one_apply]
  rw [hV]
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, X, H, u, Pairing.star_eps, sub_eq_add_neg]

theorem shift : Vᴴ * M X * V = M H := by
  simp [M, V, Pairing.deform_adjoint, Pairing.deform_mul, inner]

theorem distinct : M X ≠ M H := by
  intro h
  have e := congrArg (fun A => (A false true).snd.snd) h
  simp [M, X, H, u] at e

end Example
end Selmer.Precision

#print axioms Selmer.Precision.killed
#print axioms Selmer.Precision.monomials
#print axioms Selmer.Precision.Example.unit
#print axioms Selmer.Precision.Example.reduced
#print axioms Selmer.Precision.Example.shift
#print axioms Selmer.Precision.Example.distinct

