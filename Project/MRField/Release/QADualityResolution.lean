import MRField.Release.QADualityExpansion
import MRField.Release.QADualitySelect

/-!
# Simultaneous orthogonality and completeness on both primary groups

The action of each geometric idempotent may need a different power of
the parameter. The same choice of common exponent resolves the identity
on both twists. The proof uses uniqueness of the integral adjoint.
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

variable {A T j} {I : Type}

theorem Arithmetic.sum (s : Finset I) (u v : I → R)
    (h : ∀ i, Arithmetic A T j (u i) (v i)) :
    Arithmetic A T j (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (Arithmetic.zero : Arithmetic A T j (0 : R) 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

namespace Projection
theorem orthogonal {x y : Q} (P : Projection A T j x) (U : Projection A T j y)
    (hT : T.Positive) (h : x*y = 0) :
    P.first.e * U.first.e = 0 ∧ U.second.e * P.second.e = 0 := by
  let : CharZero k := (algebraMap k ℂ).charZero
  have e : P.first.e * U.first.e = 0 := by
    apply faithful A
    rw [map_mul,U.scaled,← mul_assoc,((P.arithmetic.left.comm.map ι).pow_right U.l).eq,
      mul_assoc,P.scaled,mul_assoc _ x y,h,mul_zero,mul_zero,map_zero]
  have a₀ := P.arithmetic.mul U.arithmetic
  rw [e] at a₀
  exact ⟨e,a₀.unique hT Arithmetic.zero⟩

variable [Fintype I] {x : I → Fraction.RatRing p (AddMonoid.End (Tors A p a K))}
    (P : ∀ i, Projection A T j (x i))

theorem second_sum (hT : T.Positive) (one : ∑ i, x i = 1) {N : ℕ}
    (big : ∀ i, (P i).l ≤ N) :
    ∑ i, E^(N-(P i).l) * (P i).second.e = E^N := by
  have e : Arithmetic A T j (∑ i, E^(N-(P i).l) * (P i).first.e)
      (∑ i, E^(N-(P i).l) * (P i).second.e) := by
    apply Arithmetic.sum
    intro i
    rw [← ((P i).arithmetic.right.comm.pow_right (N-(P i).l)).eq]
    exact (Arithmetic.parameter.pow _).mul (P i).arithmetic
  rw [sum P one big] at e
  exact e.unique hT (Arithmetic.parameter.pow _)

theorem both (hT : T.Positive) (one : ∑ i, x i = 1) :
    ∃ N, (∀ i, (P i).l ≤ N) ∧ (∑ i, E^(N-(P i).l) * (P i).first.e = E^N) ∧
        ∑ i, E^(N-(P i).l) * (P i).second.e = E^N := by
  obtain ⟨N,big,e⟩ := simultaneous P one
  exact ⟨N,big,e,second_sum P hT one big⟩

end Projection
end QADuality
#print axioms QADuality.Arithmetic.sum
#print axioms QADuality.Projection.orthogonal
#print axioms QADuality.Projection.second_sum
#print axioms QADuality.Projection.both
