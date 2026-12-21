import ECPoints.QuarticGroup

/-!
# Two independent new points on y²=x³−x over an explicit quartic

Take α with 9α⁴−22α³+15α²−2α+1=0 as specified in QuarticSquare.
P and Q are the first two points on the line in the genus-three
construction for m=1 and x₂=x₁−1. No nontrivial integer combination
of them has rational abscissa or is the identity. In particular their
images are independent modulo all rational points and torsion.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
noncomputable section
namespace ECPoints.Example
open WeierstrassCurve WeierstrassCurve.Affine

open ECPoints.Descent

instance : RationalSquares K := ⟨no_quadratic⟩

def ordinate (x : K) := (3*x^2 - 3*x + 1)/2

theorem P_on : (E K).Nonsingular alpha (ordinate alpha) := by
  apply smooth
  unfold ordinate
  linear_combination alpha_eq / 4

theorem Q_on : (E K).Nonsingular (alpha-1) (ordinate alpha-1) := by
  apply smooth
  unfold ordinate
  linear_combination alpha_eq / 4

def P : Pt K := .some P_on
def Q : Pt K := .some Q_on

theorem tests : ¬ localTest (-1) P ∧ ¬ localTest 0 Q ∧ ¬ localTest 0 (P+Q) := by
  obtain ⟨h₁,h₂,h₃⟩ := alpha_obstructions
  refine ⟨?_,?_,?_⟩
  · change ¬ SimpleSquare (alpha - -1)
    rwa [sub_neg_eq_add]
  · change ¬ SimpleSquare (alpha-1-0)
    rwa [sub_zero]
  · have hn : alpha ≠ alpha-1 := by
      intro e; apply (one_ne_zero : (1:K) ≠ 0); linear_combination e
    unfold P Q
    rw [Point.add_of_X_ne hn]
    change ¬ SimpleSquare ((E K).addX alpha (alpha-1)
      ((E K).slope alpha (alpha-1) (ordinate alpha) (ordinate alpha-1)) - 0)
    rw [Affine.slope_of_X_ne hn]
    simp only [E,Affine.addX,zero_mul,add_zero,sub_zero,sub_sub_cancel,div_one]
    convert h₃ using 2
    ring

/-- An unconditional explicit certificate of independence modulo the
base field, stated on the actual elliptic-curve group. -/
theorem independent (i j : ℤ) (h : rationalX (i • P + j • Q)) : i = 0 ∧ j = 0 :=
  independent_of_tests _ _ tests.1 tests.2.1 tests.2.2 i j h

private theorem combine {G : Type*} [AddCommGroup G] (p q : G) (i j n : ℤ) :
    n • (i • p + j • q) = (n*i) • p + (n*j) • q := by
  rw [smul_add,← mul_smul,← mul_smul]

theorem independent_mod_torsion (i j n : ℤ) (hn : n ≠ 0)
    (h : rationalX (n • (i • P + j • Q))) : i = 0 ∧ j = 0 := by
  have h' : n • (i • P+j • Q) = (n*i) • P + (n*j) • Q := combine P Q i j n
  rw [h'] at h
  obtain ⟨h₁,h₂⟩ := independent _ _ h
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hn,(mul_eq_zero.mp h₂).resolve_left hn⟩

end ECPoints.Example
#print axioms ECPoints.Example.degree_four
#print axioms ECPoints.Example.independent
#print axioms ECPoints.Example.independent_mod_torsion
