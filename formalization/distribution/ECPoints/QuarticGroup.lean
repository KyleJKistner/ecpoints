import ECPoints.QuarticDescent
import Mathlib.Tactic.Abel

/-!
# The local tests under addition

For e equal to 0 or −1 we ask whether the abscissa minus e is rational
times a square. Handle the exceptional value x=e directly by translation
by rational two-torsion. The final lemma handles arbitrary integer
relations, including the case of two even coefficients.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace ECPoints.Descent
open ECPoints.Example
variable {K : Type} [Field K] [CharZero K]
open WeierstrassCurve WeierstrassCurve.Affine

def chord (x u y v : K) := ((y-v)/(x-u))^2 - x - u

omit [CharZero K] in theorem chord_symm (x u y v : K) : chord x u y v = chord u x v y := by
  unfold chord
  rw [show v-y = -(y-v) by ring,show u-x = -(x-u) by ring, show -(y-v) / -(x-u) = (y-v) / (x-u) from neg_div_neg_eq _ _]
  ring

omit [CharZero K] in theorem chord_product {x u y v e : K}
    (hx : y^2 = x^3-x) (hu : v^2 = u^3-u) (he : e^3-e = 0) (hu' : x ≠ u) :
    (x-e)*(u-e)*(chord x u y v-e) =
      (((u-e)*y-(x-e)*v)/(x-u))^2 := by
  have hn := sub_ne_zero.mpr hu'
  unfold chord
  field_simp
  linear_combination (x-u)*(u-e)*hx - (x-u)*(x-e)*hu - (x-u)^2*he

omit [CharZero K] in theorem torsion_chord {u v e : K}
    (hu : v^2 = u^3-u) (he : e^3-e = 0) (hu' : e ≠ u) :
    chord e u 0 v - e = (3*e^2-1)/(u-e) := by
  have hn := sub_ne_zero.mpr hu'.symm
  unfold chord
  rw [show e-u = -(u-e) by ring,zero_sub,show (-v) / -(u-e) = v / (u-e) from neg_div_neg_eq _ _]
  field_simp
  linear_combination (u-e)*(hu + he)

omit [CharZero K] in theorem simple_torsion {e : K} (he : e = 0 ∨ e = -1) : SimpleSquare (3*e^2-1) := by
  rcases he with rfl|rfl
  · simpa using (simple_rat (L := K) (-1))
  · simpa using (show SimpleSquare ((3:K)*(-1)^2-1) from
      ⟨2,1,by norm_num⟩)

theorem chord_passes {x u y v e : K}
    (hx : y^2 = x^3-x) (hu : v^2 = u^3-u) (he : e = 0 ∨ e = -1)
    (hu' : x ≠ u) (h₁ : SimpleSquare (x-e)) (h₂ : SimpleSquare (u-e)) :
    SimpleSquare (chord x u y v-e) := by
  have he' : e^3-e = 0 := by rcases he with rfl|rfl <;> norm_num
  by_cases hxe : x = e
  · subst x
    have hy : y = 0 := by rw [he'] at hx; simpa using hx
    rw [hy,torsion_chord hu he' hu']
    exact (simple_torsion he).div h₂
  by_cases hue : u = e
  · subst u
    have hv : v = 0 := by rw [he'] at hu; simpa using hu
    rw [hv,chord_symm,torsion_chord hx he' hu'.symm]
    exact (simple_torsion he).div h₁
  have h₃ := simple_sq (((u-e)*y-(x-e)*v)/(x-u))
  rw [← chord_product hx hu he' hu'] at h₃
  have h₄ := h₃.div (h₁.mul h₂)
  rwa [mul_div_cancel_left₀ _ (mul_ne_zero (sub_ne_zero.mpr hxe) (sub_ne_zero.mpr hue))] at h₄

theorem test_add {p q : Pt K} {e : K} (he : e = 0 ∨ e = -1)
    (hp : localTest e p) (hq : localTest e q) :
    localTest e (p+q) := by
  cases p with
  | zero => cases q <;> exact hq
  | @some x y h =>
    cases q with
    | zero => exact hp
    | @some u v k =>
      by_cases hu : x = u
      · subst u
        have hy : y^2 = v^2 := (curve h).trans (curve k).symm
        rcases eq_or_eq_neg_of_sq_eq_sq y v hy with e₁|e₁
        · subst v
          exact double_passes _ _ he
        · rw [Point.add_of_Y_eq rfl (show y = (E K).negY x v by simpa [E,Affine.negY] using e₁)]
          exact True.intro
      rw [Point.add_of_X_ne hu]
      change SimpleSquare ((E K).addX x u ((E K).slope x u y v) - e)
      rw [Affine.slope_of_X_ne hu]
      simpa only [E,Affine.addX,zero_mul,add_zero,sub_zero,chord] using
        chord_passes (curve h) (curve k) he hu hp hq

theorem odd_pattern {p t : Pt K} (hr : rationalX (t+t+p))
    (e : K) (he : e = 0 ∨ e = -1) : localTest e p := by
  have h := test_add he (rational_passes hr e he) (double_passes (-t) e he)
  rwa [show t+t+p+(-t + -t) = p by abel] at h

variable [RationalSquares K]

/-- Descent on the coefficient pair. -/
theorem independent_of_tests (p q : Pt K)
    (hp : ¬ localTest (-1) p) (hq : ¬ localTest 0 q) (hpq : ¬ localTest 0 (p+q))
    (i j : ℤ) (hr : rationalX (i • p + j • q)) : i = 0 ∧ j = 0 := by
  by_cases h₀ : i = 0 ∧ j = 0
  · exact h₀
  let a := i / 2
  let b := j / 2
  let t := a • p + b • q
  have ha : i = 2*a ∨ i = 2*a+1 := by unfold a; omega
  have hb : j = 2*b ∨ j = 2*b+1 := by unfold b; omega
  have A : (2*a) • p = a • p + a • p := by rw [two_mul,add_zsmul]
  have B : (2*b) • q = b • q + b • q := by rw [two_mul,add_zsmul]
  rcases ha with e|e <;> rcases hb with f|f
  · have he : i • p + j • q = t+t := by rw [e,f,A,B]; unfold t; abel
    rw [he] at hr
    exact False.elim (h₀ (by
      obtain ⟨u,v⟩ := independent_of_tests p q hp hq hpq a b (rational_half t hr)
      omega))
  · have he : i • p + j • q = t+t+q := by
      rw [e,f,add_zsmul,one_zsmul,A,B]; unfold t; abel
    rw [he] at hr
    exact False.elim (hq (odd_pattern hr _ (Or.inl rfl)))
  · have he : i • p + j • q = t+t+p := by
      rw [e,f,add_zsmul,one_zsmul,A,B]; unfold t; abel
    rw [he] at hr
    exact False.elim (hp (odd_pattern hr _ (Or.inr rfl)))
  · have he : i • p + j • q = t+t+(p+q) := by
      rw [e,f,add_zsmul,one_zsmul,add_zsmul,one_zsmul,A,B]; unfold t; abel
    rw [he] at hr
    exact False.elim (hpq (odd_pattern hr _ (Or.inl rfl)))
termination_by i.natAbs + j.natAbs
decreasing_by omega

end ECPoints.Descent
