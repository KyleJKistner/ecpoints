import OAI.NumberTheory.Transcendence.Modularity.EC.Pairing

/-!
# Lifting the Kummer coboundary to the theta group

For a point A and a translation X killed by n, shift the quotient of
the two chord functions at A+X and A. Their final terms in the divisor
formula coincide. The shifted quotient therefore lifts X and satisfies
a telescoping identity in A. Rational functions are written additively.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

namespace ECPoints.Theta
open OAI.NumberTheory.Transcendence Modularity EC EC.Pairing
open Filter
variable {K : Type} [Field K] [IsAlgClosed K] {E : EC K}
  (n : ℕ) (A B X Y : E.Pt)

def lift : E.FK := τ (-A) (chordFn (A+X) n - chordFn A n)

theorem lift_div (hx : n • X = 0) : divisor (lift n A X) = n • D X := by
  rw [lift,shift_div,map_sub,chordFn_div,chordFn_div,smul_add,hx,add_zero,
    sub_sub_sub_cancel_right,D_add,smul_add,add_sub_cancel_left,map_nsmul]
  rw [← shift_add,neg_add_cancel]
  congr 1
  funext Z
  change D X (Z + 0) = _
  rw [add_zero]

theorem telescope :
    lift n A X + τ X (lift n (A + X) Y) = lift n A (X + Y) := by
  rw [lift,lift,lift,← τ_add,show X + -(A+X) = -A by abel,← map_add,add_assoc A X Y]
  congr 1
  abel

/-- The central scalar comparing two lifts with the lift of their sum. -/
def difference : E.FK :=
  lift n B Y + τ Y (lift n A X) - lift n (A+B) (X+Y)

theorem difference_div (hx : n • X = 0) (hy : n • Y = 0) :
    divisor (difference n A B X Y) = 0 := by
  have hs : n • (X + Y) = 0 := by rw [smul_add,hx,hy,zero_add]
  rw [difference,map_sub,map_add,lift_div _ _ _ hy,shift_div,lift_div _ _ _ hx,
    lift_div _ _ _ hs,add_comm X Y,D_add,map_nsmul,smul_add,sub_self]

open Classical in
def scalar : Additive Kˣ :=
  if h : divisor (difference n A B X Y) = 0 then (constant_of_divisor h.ge).choose else 0

theorem scalar_spec (hx : n • X = 0) (hy : n • Y = 0) :
    E.constant (scalar n A B X Y) = difference n A B X Y := by
  rw [scalar,dite_eq_left (difference_div n A B X Y hx hy)]
  exact (constant_of_divisor (difference_div n A B X Y hx hy).ge).choose_spec.symm

theorem interchange (X' Y' : E.Pt) :
    difference n A B X Y + τ (X+Y) (difference n (A+X) (B+Y) X' Y') -
      difference n A B (X+X') (Y+Y') =
    τ Y (diff X (lift n (B+Y) Y') - diff Y' (lift n A X)) := by
  rw [difference,difference,difference,
    show X+X'+(Y+Y') = X+Y+(X'+Y') by abel,← telescope n (A+B) (X+Y) (X'+Y'),
    show A+B+(X+Y) = A+X+(B+Y) by abel,← telescope n B,← telescope n A,
    diff_eq,diff_eq]
  simp only [map_add,map_sub,← τ_add,show X+Y = Y+X from add_comm _ _,
    show Y+Y'+X = Y+X+Y' by abel]
  abel

variable {n} (P Q R S : E.torsion n)

theorem scalar_cup :
    scalar n A B P.val Q.val + scalar n (A+P.val) (B+Q.val) R.val S.val -
      scalar n A B (P+R).val (Q+S).val = pair P S := by
  apply E.constant_injective
  rw [map_sub,map_add,scalar_spec _ _ _ _ _ (killed P) (killed Q),
    scalar_spec _ _ _ _ _ (killed R) (killed S),
    scalar_spec _ _ _ _ _ (killed (P+R)) (killed (Q+S)),pair_spec]
  have e := interchange n A B P.val Q.val R.val S.val
  rw [τ_fixed _ (difference_div n _ _ _ _ (killed R) (killed S)),
    diff_congr P.val ((lift_div n (B+Q.val) _ (killed S)).trans (fn_div S).symm),
    diff_congr S.val ((lift_div n A _ (killed P)).trans (fn_div P).symm)] at e
  exact e.trans (τ_fixed _ (comm_div P S))

end ECPoints.Theta

#print axioms ECPoints.Theta.scalar_cup
