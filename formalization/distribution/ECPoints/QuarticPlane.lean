import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A plane quartic with two maps to a given elliptic curve

The arithmetic input is y² = x³ + A*x + B and the pencil of lines
y = m*x + t. Two ordered abscissas x,y determine the third one z.
These are polynomial identities and nonsingularity tests. The geometric
deductions via Bézout, adjunction and monodromy are in the accompanying note.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ECPoints.QuarticPlane
variable {k : Type*} [Field k]

def third (m x y : k) := m^2-x-y

def sym2 (x y z : k) := x*y + (x+y)*z

def bad (A B m : k) := m^8 + 18*A*m^4 + 108*B*m^2 - 27*A^2

def form (A B m x y u : k) : k :=
  (A*u^2-sym2 x y (m^2*u-x-y))^2 -
    4*m^2*(B*u^4+x*y*(m^2*u-x-y)*u)

def lineX (A B m t x : k) : k := x^3 + A*x + B - (m*x+t)^2

/-- Vieta in both variables. The affine equation is exactly the sole
remaining constraint once the first two symmetric functions are fixed. -/
theorem intercept [CharZero k] {A B m x y : k} (hm : m ≠ 0) (h : form A B m x y 1 = 0) :
    ∃ t, A - sym2 x y (third m x y) = 2*m*t ∧
         x*y*third m x y = t^2-B := by
  let t := (A-sym2 x y (third m x y))/(2*m)
  have ht : A-sym2 x y (third m x y) = 2*m*t := by
    unfold t
    field_simp
  refine ⟨t,ht,?_⟩
  simp only [form, one_pow,mul_one] at h
  change (A-sym2 x y (third m x y))^2 - 4*m^2*(B+x*y*third m x y) = 0 at h
  rw [ht] at h
  apply mul_left_cancel₀ (show (4:k)*m^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hm))
  linear_combination -h

theorem factors {A B m t x y z : k} (hs : x+y+z = m^2)
    (hl : A - sym2 x y z = 2*m*t) (hc : x*y*z = t^2-B) (u : k) :
    lineX A B m t u = (u-x)*(u-y)*(u-z) := by
  unfold lineX
  unfold sym2 at hl
  linear_combination u^2 * hs + u * hl + hc

theorem three_points [CharZero k] {A B m x y : k} (hm : m ≠ 0) (h : form A B m x y 1 = 0) :
    ∃ t, lineX A B m t x = 0 ∧ lineX A B m t y = 0 ∧
      lineX A B m t (third m x y) = 0 := by
  obtain ⟨t,ht,hc⟩ := intercept hm h
  have hs : x + y + third m x y = m^2 := by unfold third; ring
  exact ⟨t,by simp [factors hs ht hc],by simp [factors hs ht hc],
    by simp [factors hs ht hc]⟩

/-- Triple roots occur only at slopes in a fixed degree-eight equation. -/
theorem triple {A B m t x : k} (hs : x+x+x = m^2)
    (hl : A - sym2 x x x = 2*m*t) (hc : x*x*x = t^2-B) :
    bad A B m = 0 := by
  have hq := congrArg (fun a : k => a^2) hl
  change (A-sym2 x x x)^2 = (2*m*t)^2 at hq
  unfold sym2 at hq
  rw [show (2*m*t)^2 = 4*m^2*t^2 by ring,
    show t^2 = x*x*x+B by linear_combination -hc,← hs] at hq
  unfold bad
  rw [show m^8 = (m^2)^4 by ring,show m^4 = (m^2)^2 by ring,← hs]
  linear_combination -27*hq

/-- A repeated intersection with ordinate zero forces the original cubic
to be singular. This lemma is independent of the slope exclusion. -/
theorem double_vertical {A B m t x y : k} (hs : x+x+y = m^2)
    (hl : A - sym2 x x y = 2*m*t) (hc : x*x*y = t^2-B)
    (hv : t + m*x = 0) : 4*A^3+27*B^2 = 0 := by
  have ht : t = -m*x := by linear_combination hv
  rw [ht] at hl hc
  unfold sym2 at hl
  have hA : A = -3*x^2 := by linear_combination hl + 2*x*hs
  have hB : B = 2*x^3 := by linear_combination hc - x^2*hs
  rw [hA,hB]
  ring

/-- Homogeneous expansion in the transverse coordinate at infinity. -/
theorem transverse (A B m x y u : k) :
    form A B m x y u =
    (x^2+x*y+y^2)^2 - 2*m^2*(x^3+y^3)*u +
      (m^4*(x-y)^2+2*A*(x^2+x*y+y^2))*u^2 -
      2*A*m^2*(x+y)*u^3 + (A^2-4*m^2*B)*u^4 := by
  unfold form sym2
  ring

theorem at_infinity [CharZero k] {A B m x y : k} (hm : m ≠ 0) (hp : x ≠ 0 ∨ y ≠ 0)
    (h : form A B m x y 0 = 0) :
    x^2+x*y+y^2 = 0 ∧ -2*m^2*(x^3+y^3) ≠ 0 := by
  rw [transverse] at h
  have he : x^2+x*y+y^2 = 0 := by simpa using h
  have hx : x ≠ 0 := by
    intro e
    subst x
    simp at he hp
    exact hp he
  have hv : x^3+y^3 = 2*x^3 := by linear_combination (y-x)*he
  refine ⟨he,?_⟩
  rw [hv]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hm))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))


/-- The first-order term in x. Interchange x and y for the other partial. -/
def dx (A m x y : k) :=
  2*(x-third m x y)*(A-sym2 x y (third m x y)+2*m^2*y)

theorem swap (A B m x y u : k) : form A B m x y u = form A B m y x u := by
  unfold form sym2
  ring

theorem first_order (A B m x y u : k) :
    form A B m (x+u) y 1 = form A B m x y 1 + dx A m x y * u +
    u^2*((x-third m x y+u)^2 + 2*(A-sym2 x y (third m x y)) + 4*m^2*y) := by
  unfold form dx sym2 third
  ring

private theorem split_gradient [CharZero k] {A m x y t : k} (hm : m ≠ 0)
    (ht : A-sym2 x y (third m x y) = 2*m*t) (grad : dx A m x y = 0) :
    x = third m x y ∨ t + m*y = 0 := by
  have h : (x-third m x y)*(t+m*y) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:k) ≠ 0) hm)
    unfold dx at grad
    rw [ht] at grad
    linear_combination grad
  simpa [sub_eq_zero] using h

/-- Nonsingular on the entire affine plane, including repeated roots. -/
theorem affine [CharZero k] {A B m x y : k} (hm : m ≠ 0)
    (smooth : 4*A^3+27*B^2 ≠ 0) (generic : bad A B m ≠ 0)
    (h : form A B m x y 1 = 0) : dx A m x y ≠ 0 ∨ dx A m y x ≠ 0 := by
  by_contra! hg
  obtain ⟨t,ht,hc⟩ := intercept hm h
  have ht' : A-sym2 y x (third m y x) = 2*m*t := by
    rw [← ht]; unfold third sym2; ring
  have hy := split_gradient hm ht' hg.2
  rw [show third m y x = third m x y by unfold third; ring] at hy
  have hx := split_gradient hm ht hg.1
  generalize hz : third m x y = z at hc ht hx hy
  have hs : x+y+z = m^2 := by rw [← hz]; unfold third; ring
  clear hz
  rcases hx with h₁|h₁ <;> rcases hy with h₂|h₂
  · subst x; subst y
    exact generic (triple hs ht hc)
  · subst z
    apply smooth
    exact double_vertical (x := x) (y := y) (m := m) (t := t)
      (by linear_combination hs) (by unfold sym2 at *; linear_combination ht)
      (by linear_combination hc) h₂
  · subst z
    apply smooth
    exact double_vertical (x := y) (y := x) (m := m) (t := t)
      (by linear_combination hs) (by unfold sym2 at *; linear_combination ht)
      (by linear_combination hc) h₁
  · have e : x = y := by
      apply mul_left_cancel₀ hm
      linear_combination h₂-h₁
    subst y
    exact smooth (double_vertical hs ht hc h₁)

/-- Stability of the limiting height matrix with diagonal 2 and
off-diagonal −1. Any error in each entry of less than 1/2 suffices. -/
theorem positive_gram {a b c ε : ℝ} (small : ε < 1/2)
    (ha : 2-ε ≤ a) (hc : 2-ε ≤ c) (hb : |b| ≤ 1+ε)
    (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < a*x^2 + 2*b*x*y + c*y^2 := by
  have hp : 0 < x^2+y^2 := by
    rcases hxy with hx|hy <;> positivity
  have hp' : 0 < (1-2*ε)*(x^2+y^2) := mul_pos (by linarith) hp
  have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg y)
  obtain ⟨l,r⟩ := abs_le.mp hb
  have h₃ := mul_nonneg (show 0 ≤ 1+ε+b by linarith) (sq_nonneg (x+y))
  have h₄ := mul_nonneg (show 0 ≤ 1+ε-b by linarith) (sq_nonneg (x-y))
  nlinarith

end ECPoints.QuarticPlane

#print axioms ECPoints.QuarticPlane.three_points
#print axioms ECPoints.QuarticPlane.affine
#print axioms ECPoints.QuarticPlane.at_infinity
#print axioms ECPoints.QuarticPlane.positive_gram
