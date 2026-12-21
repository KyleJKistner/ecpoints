import ECPoints.Dyadic
import ECPoints.LocalProduct

/-!
# Which dyadic cases enter the cubic calculation?

We use d = v₂(Δ), b = v₂(c₆), a = v₂(c₄) after the common scaling of
Cowland Kellock–Dokchitser, Appendix A. The input valuations b,a are capped
at 9,7. This includes infinite valuations. All the inequalities below use
the normalized, potentially good case.
-/
namespace ECPoints.Dyadic
open Row

/-- The potential-good inequality, and the valuation constraints from
2^(3a) x³ - 2^(2b) y² = 27·2^(6+d) z with odd units x,y,z. -/
def admissible (d b a : Nat) : Bool :=
  d ≤ 3*a && (if 3*a == 2*b then 3*a < 6+d else min (3*a) (2*b) == 6+d)

/-- All potentially good normalized rows of the printed table. -/
def classify : Nat → Nat → Nat → Option Row
  | 0, 0, 0 => some nhy
  | 0, 3, 3 => some r033
  | 0, 3, a => if a ≥ 4 then some hy else none
  | 0, 4, 2 => some r042
  | 0, 5, 2 => some r052
  | 0, b, 2 => if b ≥ 6 then some r062 else none
  | 1, 3, 2 => some r132
  | 2, 3, 2 => some hzy
  | 2, 4, 3 => some r243
  | 2, 4, a => if a ≥ 4 then some hy else none
  | 3, 3, 2 => some nhz
  | 3, 5, 3 => some r353
  | 3, b, 3 => if b ≥ 6 then some r363 else none
  | 4, 5, 4 => some r454
  | 4, 5, 5 => some r455
  | 4, 5, a => if a ≥ 6 then some minus else none
  | 6, 6, 5 => some nhx
  | 6, 6, a => if a ≥ 6 then some hy else none
  | 6, 7, 4 => some r674
  | 6, 8, 4 => some r684
  | 6, b, 4 => if b ≥ 9 then some r694 else none
  | 7, 6, 4 => some r764
  | 8, 6, 4 => some r864
  | 8, 7, 5 => some r875
  | 8, 7, 6 => some r876
  | 8, 7, a => if a ≥ 7 then some minus else none
  | 9, 6, 4 => some r964
  | 9, 8, 5 => some r985
  | 9, b, 5 => if b ≥ 9 then some r995 else none
  | 10, 6, 4 => some r1064
  | 10, 8, 6 => some r1086
  | 10, 8, a => if a ≥ 7 then some hy else none
  | 11, 6, 4 => some r1164
  | d, 3, 2 => if d ≥ 4 then some nhy else none
  | _, _, _ => none

def shifted (d b a : Nat) :=
  if d < 6 then classify (d+6) (b+3) (a+2) else classify (d-6) (b-3) (a-2)

/-- No missing row is accepted. Inactive cases have a dummy even test. -/
def coverage (d b a : Nat) : Bool :=
  !admissible d b a || match classify d b a with
    | none => false
    | some r => twice r == minus || shifted d b a == some (twice r)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem covered (d : Fin 12) (b : Fin 10) (a : Fin 8) :
    coverage d b a = true := by
  revert d b a
  decide +kernel

/-- Nonarchimedean constraints force d < 12 before capping.
Finite sentinels larger than both cutoffs can represent zero invariants. -/
theorem normalized {d b a : ℕ} (norm : d < 12 ∨ b < 6 ∨ a < 4)
    (had : admissible d b a = true) :
    d < 12 ∧ admissible d (min b 9) (min a 7) = true := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  split_ifs at * <;> simp only [decide_eq_true_eq, beq_iff_eq] at * <;> omega

/-- The local numerator of the six ramified quadratic classes is zero. -/
theorem dyadic_zero (r : Row) (x y z : ℕ) (hx : x < 64) (hy' : y < 64) (hz : z < 4)
    (ox : x % 2 = 1) (oy : y % 2 = 1) (oz : z % 2 = 1)
    (hdisc : compatible r x y z = true) (hsw : W r x y z 1 ≠ W r x y z 5) :
    -2 * (sign (W r x y z 63) + sign (W r x y z 59)) +
    sign (W (twice r) x y z 1) + sign (W (twice r) x y z 5) -
    sign (W (twice r) x y z 63) - sign (W (twice r) x y z 59) = 0 :=
  weighted_zero r x y z (active_and_balanced hx hy' hz ox oy oz hdisc hsw).2

end ECPoints.Dyadic
