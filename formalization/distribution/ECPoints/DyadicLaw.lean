import ECPoints.Valuations
import Mathlib.Data.Int.ModEq

/-!
# The dyadic implication from normalized valuations to local mass

No use is made of any rank or field-counting hypothesis. The external
input is the interpretation of the KD sign table and the local induction
and weight formulas of Local Signs §§2–3. The sign of the totally ramified
cubic can be arbitrary.
-/
namespace ECPoints.Dyadic
open Row LocalProduct
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

theorem dichotomy (a b c d e f : Bool)
    (h : -2 * (sign a + sign b) + sign c + sign d - sign e - sign f = 0) :
    (sign a + sign b = 0 ∧ sign c + sign d - sign e - sign f = 0) ∨
    (sign a = sign b ∧ sign b = sign c ∧ sign c = sign d ∧
     sign d = -sign e ∧ sign e = sign f) := by
  revert a b c d e f
  decide +kernel

/-- Row of the normalized curve. The default is ruled out below. -/
def rowAt (d b a : ℕ) := (classify d (min b 9) (min a 7)).getD minus

theorem both_rows {d b a : ℕ} (norm : d < 12 ∨ b < 6 ∨ a < 4)
    (had : admissible d b a = true) (active : twice (rowAt d b a) ≠ minus) :
    classify d (min b 9) (min a 7) = some (rowAt d b a) ∧
    shifted d (min b 9) (min a 7) = some (twice (rowAt d b a)) := by
  obtain ⟨hd,h⟩ := normalized norm had
  have all := covered ⟨d,hd⟩ ⟨min b 9,by omega⟩ ⟨min a 7,by omega⟩
  change coverage d (min b 9) (min a 7) = true at all
  simp only [rowAt] at active ⊢
  simp only [coverage,h,Bool.not_true,Bool.false_or] at all
  cases he : classify d (min b 9) (min a 7) with
  | none => simp [he] at all
  | some r =>
    simp [he] at active
    simp [he,active] at all
    exact ⟨rfl, all⟩

/-- The six signs are in order −1,−5,2,10,−2,−10, with the Hilbert
symbol and discriminant weights applied in the following numerator. -/
def bracket (r s : Row) (x y z : ℕ) : ℤ :=
    -2 * (sign (W r x y z 63) + sign (W r x y z 59)) +
    sign (W s x y z 1) + sign (W s x y z 5) -
    sign (W s x y z 63) - sign (W s x y z 59)

noncomputable def dyadicMass (r s : Row) (x y z : ℕ) (neg : Bool) : ℝ :=
    (2 * ((sign (W r x y z 1) : ℝ) * (bracket r s x y z : ℝ) / 8) +
      (if neg then (-1 : ℝ) else 1)) / 7

/-- Includes the two alternatives of Local Signs, Lemma 3.1. -/
theorem dyadic_law {d b a x y z : ℕ} (norm : d < 12 ∨ b < 6 ∨ a < 4)
    (had : admissible d b a = true)
    (hx : x < 64) (hy' : y < 64) (hz : z < 4)
    (ox : x % 2 = 1) (oy : y % 2 = 1) (oz : z % 2 = 1)
    (hdisc : compatible (rowAt d b a) x y z = true)
    (hsw : W (rowAt d b a) x y z 1 ≠ W (rowAt d b a) x y z 5) (neg : Bool) :
    let r := rowAt d b a
    let s := twice r
    let R := W r x y z
    let S := W s x y z
    classify d (min b 9) (min a 7) = some r ∧ shifted d (min b 9) (min a 7) = some s ∧
    ((sign (R 63) + sign (R 59) = 0 ∧ sign (S 1) + sign (S 5) - sign (S 63) - sign (S 59) = 0) ∨
       (sign (R 63) = sign (R 59) ∧ sign (R 59) = sign (S 1) ∧ sign (S 1) = sign (S 5) ∧
        sign (S 5) = -sign (S 63) ∧ sign (S 63) = sign (S 59))) ∧
    LocalLaw 2 (dyadicMass r s x y z neg) := by
  obtain ⟨h₁,h₂⟩ := active_and_balanced hx hy' hz ox oy oz hdisc hsw
  obtain ⟨h₃,h₄⟩ := both_rows norm had h₁
  have hb : bracket (rowAt d b a) (twice (rowAt d b a)) x y z = 0 :=
    weighted_zero _ _ _ _ h₂
  refine ⟨h₃,h₄,dichotomy _ _ _ _ _ _ hb,?_⟩
  simpa only [dyadicMass,hb,Int.cast_zero,mul_zero,zero_div,zero_add] using wild_two neg

end ECPoints.Dyadic
