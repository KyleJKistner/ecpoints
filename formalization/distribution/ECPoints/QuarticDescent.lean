import ECPoints.QuarticSquare
import Mathlib.AlgebraicGeometry.EllipticCurve.Group

/-!
# Two-descent for the quartic example on y²=x³−x

The argument uses Mathlib's actual group of nonsingular affine points.
Having rational abscissa (including the origin) is stable under taking
halves in this field. The two square-class conditions suffice to detect
three nonzero coefficient patterns mod 2.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace ECPoints.Descent
open ECPoints.Example
variable {K : Type} [Field K] [CharZero K]
open WeierstrassCurve WeierstrassCurve.Affine

def E (K : Type) [Field K] : Affine K := ⟨0,0,0,-1,0⟩

abbrev Pt (K : Type) [Field K] := (E K).Point

omit [CharZero K] in theorem curve {x y : K} (h : (E K).Nonsingular x y) : y^2 = x^3-x := by
  have a := (Affine.nonsingular_iff x y).mp h
  simpa [Affine.equation_iff,E,sub_eq_add_neg] using a.1

theorem smooth {x y : K} (h : y^2 = x^3-x) : (E K).Nonsingular x y := by
  rw [Affine.nonsingular_iff,Affine.equation_iff]
  constructor
  · simpa [E,sub_eq_add_neg] using h
  · simp only [E,zero_mul,add_zero,sub_zero]
    by_contra! he
    have hy : y = 0 := by linear_combination he.2/2
    have h₀ : x^3-x = 0 := by rw [← h,hy]; norm_num
    have h₁ : 3*x^2-1 = 0 := by linear_combination -he.1
    have hx : x = 0 := by linear_combination (x*h₁-3*h₀)/2
    norm_num [hx] at h₁

def rationalX : Pt K → Prop
  | .zero => True
  | @Point.some _ _ _ x _ _ => ∃ q : ℚ, (q:K) = x

def localTest (e : K) : Pt K → Prop
  | .zero => True
  | @Point.some _ _ _ x _ _ => SimpleSquare (x-e)

theorem rational_passes {p : Pt K} (hp : rationalX p) (e : K) (he : e = 0 ∨ e = -1) :
    localTest e p := by
  cases p with
  | zero => trivial
  | @some x y h =>
    change ∃ q : ℚ, (q:K) = x at hp
    obtain ⟨q,rfl⟩ := hp
    change SimpleSquare ((q:K)-e)
    rcases he with rfl|rfl
    · simpa using (simple_rat (L := K) q)
    · simpa using (simple_rat (L := K) (q-(-1)))

def dup (x y : K) := ((3*x^2-1)/(2*y))^2-2*x

theorem dup_eq {x y : K} (hy : y ≠ (E K).negY x y) :
    (E K).addX x x ((E K).slope x x y y) = dup x y := by
  rw [Affine.slope_of_Y_ne rfl hy]
  simp only [E,Affine.addX,Affine.negY,sub_zero,zero_mul,mul_zero,add_zero,dup]
  rw [show y - -y = 2*y by ring,show (3:K)*x^2 + -1 = 3*x^2 - 1 by ring]
  ring

theorem dup_squares {x y : K} (h : y^2 = x^3-x) (hy : y ≠ 0) :
    dup x y = ((x^2+1)/(2*y))^2 ∧
    dup x y - 1 = ((x^2-2*x-1)/(2*y))^2 ∧
    dup x y + 1 = ((x^2+2*x-1)/(2*y))^2 := by
  unfold dup
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> simp only [mul_pow,h] <;> ring

omit [CharZero K] in theorem ord_ne {x y : K} (hy : y ≠ (E K).negY x y) : y ≠ 0 := by
  intro e
  exact hy (by simp [e,E,Affine.negY])

theorem double_passes (p : Pt K) (e : K) (he : e = 0 ∨ e = -1) :
    localTest e (p+p) := by
  cases p with
  | zero => exact True.intro
  | @some x y h =>
    by_cases h₀ : y = (E K).negY x y
    · rw [Point.add_self_of_Y_eq h₀]; trivial
    rw [Point.add_self_of_Y_ne h₀]
    change SimpleSquare ((E K).addX x x ((E K).slope x x y y) - e)
    rw [dup_eq h₀]
    obtain ⟨h₁,_,h₂⟩ := dup_squares (curve h) (ord_ne h₀)
    rcases he with rfl|rfl
    · rw [sub_zero,h₁]
      exact simple_sq _
    · rw [sub_neg_eq_add,h₂]
      exact simple_sq _

class RationalSquares (K : Type) [Field K] : Prop where
  rational : ∀ (x : K) (q : ℚ), x^2 = (q:K) → ∃ r : ℚ, (r:K) = x

variable [RationalSquares K]

/-- The three explicit square roots in the doubling formula all belong
to the base when the double has rational abscissa. -/
theorem half_rat {x y : K} (h : y^2 = x^3-x) (hy : y ≠ 0)
    (q : ℚ) (hq : dup x y = (q:K)) : ∃ r : ℚ, (r:K) = x := by
  obtain ⟨h₁,h₂,h₃⟩ := dup_squares h hy
  obtain ⟨a,ha⟩ := RationalSquares.rational _ q (h₁.symm.trans hq)
  obtain ⟨b,hb⟩ := RationalSquares.rational _ (q-1) (h₂.symm.trans (by rw [hq]; push_cast; rfl))
  obtain ⟨c,hc⟩ := RationalSquares.rational _ (q+1) (h₃.symm.trans (by rw [hq]; push_cast; rfl))
  refine ⟨(c-b)/(2*a-b-c),?_⟩
  push_cast
  rw [ha,hb,hc]
  have hden : 2*((x^2+1)/(2*y)) - (x^2-2*x-1)/(2*y) - (x^2+2*x-1)/(2*y) = 2/y := by
    field_simp; ring
  rw [hden]
  field_simp
  ring

theorem rational_half (p : Pt K) (hp : rationalX (p+p)) : rationalX p := by
  cases p with
  | zero => trivial
  | @some x y h =>
    change ∃ q : ℚ, (q:K) = x
    by_cases h₀ : y = (E K).negY x y
    · have hy : y = 0 := by
        simp only [E,Affine.negY,zero_mul,sub_zero] at h₀
        linear_combination h₀ / 2
      have hx : x*(x-1)*(x+1) = 0 := by
        have he := curve h
        rw [hy] at he
        linear_combination -he
      simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at hx
      rcases hx with (rfl|rfl)|rfl
      · exact ⟨0,by norm_num⟩
      · exact ⟨1,by norm_num⟩
      · exact ⟨-1,by norm_num⟩
    rw [Point.add_self_of_Y_ne h₀] at hp
    change ∃ q : ℚ, (q:K) = (E K).addX x x ((E K).slope x x y y) at hp
    rw [dup_eq h₀] at hp
    obtain ⟨q,hq⟩ := hp
    exact half_rat (curve h) (ord_ne h₀) q hq.symm

end ECPoints.Descent
