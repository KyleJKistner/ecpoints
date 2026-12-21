import ECPoints.QuarticLineTests

/-!
# An entire congruence class of quartic sections with rank gain at least two

For any three integers a, b, c let u=1+715a, v=1+715b, w=1+715c.
Take the line v y = u x - w in the two abscissas of the symmetric
plane quartic with slope 1. The field of its intersection has degree
four and the two points give a rank gain of at least two. No density,
height or specialization theorem enters this proof.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ECPoints.Lines.Line
open WeierstrassCurve WeierstrassCurve.Affine
open Descent
variable (l : Line)

def ord : l.K := (l.x^2+l.x*l.y+l.y^2+l.x-l.y-1)/2

theorem quartic :
    ((l.A:l.K)*l.x^2+l.B*l.x+l.C₀)^2 = 4*l.v^4*(l.x^3-l.x) := by
  have e := l.theta_root
  rw [value,← l.theta_eq,D₃,D₂,D₁,D₀] at e
  push_cast at e
  apply mul_left_cancel₀ (pow_ne_zero 6 l.A_ne)
  linear_combination e

theorem ord_eq :
    2*l.v^2*l.ord = (l.A:l.K)*l.x^2+l.B*l.x+l.C₀ := by
  unfold ord y A B C₀
  push_cast
  field_simp [l.v_ne]
  ring

theorem on_curve : l.ord^2 = l.x^3-l.x := by
  have h := l.quartic
  rw [← l.ord_eq] at h
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:l.K) ≠ 0) (pow_ne_zero 4 l.v_ne))
  linear_combination h

theorem P_on : (E l.K).Nonsingular l.x l.ord := smooth l.on_curve

theorem Q_on : (E l.K).Nonsingular l.y (l.ord+l.y-l.x) := by
  apply smooth
  have h := l.on_curve
  unfold ord at h ⊢
  linear_combination h

def P : Pt l.K := .some l.P_on
def Q : Pt l.K := .some l.Q_on

theorem tests : ¬ localTest (-1) l.P ∧ ¬ localTest 0 l.Q ∧ ¬ localTest 0 (l.P+l.Q) := by
  obtain ⟨h₁,h₂,h₃⟩ := l.obstructions
  refine ⟨?_,?_,?_⟩
  · change ¬ Example.SimpleSquare (l.x - -1)
    rwa [sub_neg_eq_add]
  · change ¬ Example.SimpleSquare (l.y-0)
    rwa [sub_zero]
  · unfold P Q
    rw [Point.add_of_X_ne l.different]
    change ¬ Example.SimpleSquare ((E l.K).addX l.x l.y
      ((E l.K).slope l.x l.y l.ord (l.ord+l.y-l.x)) - 0)
    rw [Affine.slope_of_X_ne l.different]
    simp only [E,Affine.addX,zero_mul,add_zero,sub_zero]
    convert h₃ using 2
    rw [show l.ord - (l.ord+l.y-l.x) = l.x-l.y by ring, div_self (sub_ne_zero.mpr l.different)]
    ring

theorem independent (i j : ℤ) (h : rationalX (i • l.P + j • l.Q)) : i = 0 ∧ j = 0 :=
  independent_of_tests _ _ l.tests.1 l.tests.2.1 l.tests.2.2 i j h

/-- A rank theorem over a family of explicit degree-four number fields. -/
theorem rank_gain : Module.rank ℤ E0⟮ℚ⟯ + 2 ≤ Module.rank ℤ E0⟮l.K⟯ :=
  rank_gain_of_tests l.tests.1 l.tests.2.1 l.tests.2.2

theorem uniform (a b c : ℤ) :
    let l : Line := ⟨a,b,c⟩
    Module.finrank ℚ l.K = 4 ∧ Module.rank ℤ E0⟮ℚ⟯ + 2 ≤ Module.rank ℤ E0⟮l.K⟯ :=
  ⟨degree_four _, rank_gain _⟩

end ECPoints.Lines.Line

#print axioms ECPoints.Lines.Line.independent
#print axioms ECPoints.Lines.Line.uniform
