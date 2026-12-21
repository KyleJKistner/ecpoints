import Lean.Elab.Tactic.Omega

/-!
# The dyadic cancellation in Local Signs, Lemma 3.1

This is a finite implication from the normalized root-number table.
See Cowland Kellock and Dokchitser, Appendix A. The arguments x,y,z are
the odd parts of c4,c6,Δ. A sign is encoded by true for +1. We work with
unsigned representatives of units modulo 64.
-/
namespace ECPoints.Dyadic

/-- Residue tests. Each name reads the triple (d,b,a) in that order.
The last representative of a constant tail includes the infinite valuation.
The inactive tests are recorded only for the comparison at 1 and 5. -/
inductive Row where
  | r033 | r042 | r052 | r062 | r132 | r243 | r674 | r684 | r694
  | r764 | r875 | r964 | r454 | r455 | r864 | r876 | r1064 | r1164
  | hy | nhy | hzy | nhz | nhx | r353 | r363 | r985 | r995 | r1086 | minus
  deriving DecidableEq

open Row

def h (a : Nat) := a % 4 == 1

def pos : Row → Nat → Nat → Nat → Bool
  | r033, x, y, _ => y%8 == 1 || y%8 == (if h x then 7 else 3)
  | r042, x, y, _ => !h x || (x+4*y)%16 == 9 || (x+4*y)%16 == 13
  | r052, x, y, _ => h x && (x+8*y)%16 != 5 && (x+8*y)%16 != 9
  | r062, x, _, _ => x%16 == 5 || x%16 == 9
  | r132, x, y, _ => (x+4*y)%16 == 3 || x%16 == 11
  | r243, x, y, _ => (x+y)%8 == 0 || (x+y)%8 == 6
  | r674, x, y, _ => h x || (x+12*y)%16 == 7 || (x+12*y)%16 == 11
  | r684, x, y, _ => (x+8*y)%16 == 7 || (x+8*y)%16 == 11
  | r694, x, _, _ => x%16 == 7 || x%16 == 11
  | r764, x, y, _ => y%8 == 5 || y%8 == (5*x)%8
  | r875, x, y, _ => (2*x+y)%8 == 7 || y%8 == 3
  | r964, x, y, _ => (x+2*y)%32 == 11 || y%8 == 7
  | r454, x, y, _ => h x && (h y || (x*y)%8 == 3)
  | r455, _, y, _ => !h y || y%8 == 5
  | r864, x, y, _ => (x+2*y)%16 == 3 || (x+2*y)%32 == 23
  | r876, x, y, _ => !h y || (2*x+y)%8 == 3
  | r1064, x, y, _ => h y || (x+62*y)%64 == 3 || (x+62*y)%64 == 19
  | r1164, _, y, _ => h y || y%8 == 3
  | hy, _, y, _ => h y
  | nhy, _, y, _ => !h y
  | hzy, _, y, z => h (z*y)
  | nhz, _, _, z => !h z
  | nhx, x, _, _ => !h x
  | r353, x, y, _ => (2*y+x)%8 == 1 || (2*y+x)%8 == 3
  | r363, x, _, _ => x%8 == 5 || x%8 == 7
  | r985, x, y, _ => (2*y+x)%8 == 1 || (2*y+x)%8 == 7
  | r995, x, _, _ => x%8 == 1 || x%8 == 3
  | r1086, x, y, _ => !h (x*y)
  | minus, _, _, _ => false

/-- Normalized row for a twist by twice a unit. Entries in the default
branch have W(5)=W(1) and no even twist is used for them. -/
def twice : Row → Row
  | r033 => nhx | r042 => r674 | r052 => r684 | r062 => r694
  | r132 => r764 | r243 => r875 | r674 => r042 | r684 => r052
  | r694 => r062 | r764 => r132 | r875 => r243 | r964 => nhz
  | r454 => r1086 | r455 => hy | r864 => hzy | r876 => hy
  | r1064 | r1164 => nhy
  | _ => minus

/-- Only three rows need information from the discriminant relation.
The congruences are necessary, and need not be sufficient. -/
def compatible : Row → Nat → Nat → Nat → Bool
  | r764, x, y, z => (x*x*x)%4 == (y*y+54*z)%4
  | r864, x, y, z => (x*x*x)%16 == (y*y+108*z)%16
  | r964, x, y, z => (x*x*x)%16 == (y*y+216*z)%16
  | _, _, _, _ => true

def W (r : Row) (x y z u : Nat) : Bool :=
  pos r (x*u*u) (y*u*u*u) (z*u*u*u*u*u*u)

/-- R has two entries with weight 2 each. S has four entries with
weight 1 each. The minus signs of the last two S terms come from h(u).
Both sums have total weight 4, so equating positive weights suffices. -/
def balanced (r : Row) (x y z : Nat) : Bool :=
  let a := W r x y z
  let b := W (twice r) x y z
  2*((a 63).toNat + (a 59).toNat) ==
    (b 1).toNat + (b 5).toNat + (!b 63).toNat + (!b 59).toNat

def test (r : Row) (x y z : Nat) : Bool :=
  !compatible r x y z || W r x y z 1 == W r x y z 5 || (twice r != minus && balanced r x y z)

def checkOdd (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f (2*n+1) && checkOdd f n

theorem checked {f : Nat → Bool} {n : Nat} (H : checkOdd f n = true)
    {i : Nat} (hi : i < n) : f (2*i+1) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkOdd, Bool.and_eq_true] at H
    by_cases e : i = n
    · exact e ▸ H.1
    · exact ih H.2 (by omega)

def allTests (r : Row) : Bool :=
  checkOdd (fun x => checkOdd (fun y => test r x y 1 && test r x y 3) 32) 32

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Kernel reduction of all residue tests, including the inactive rows. -/
theorem table (r : Row) : allTests r = true := by
  cases r <;> decide +kernel

theorem active_and_balanced {r : Row} {x y z : Nat}
    (hx : x < 64) (hy' : y < 64) (hz : z < 4)
    (ox : x % 2 = 1) (oy : y % 2 = 1) (oz : z % 2 = 1)
    (eqn : compatible r x y z = true)
    (switch : W r x y z 1 ≠ W r x y z 5) :
    twice r ≠ minus ∧ balanced r x y z = true := by
  have h₁ := checked (table r) (i := x/2) (by omega)
  rw [show 2*(x/2)+1 = x by omega] at h₁
  have h₂ := checked h₁ (i := y/2) (by omega)
  rw [show 2*(y/2)+1 = y by omega, Bool.and_eq_true] at h₂
  have ht : test r x y z = true := by
    rcases show z = 1 ∨ z = 3 by omega with h | h
    · exact h.symm ▸ h₂.1
    · exact h.symm ▸ h₂.2
  simpa [test, eqn, switch] using ht

def sign (b : Bool) : Int := 2 * (b.toNat : Int) - 1

/-- This is the numerator in Local Signs §3, before multiplication by W(1). -/
theorem weighted_zero (r : Row) (x y z : Nat)
    (hb : balanced r x y z = true) :
    -2 * (sign (W r x y z 63) + sign (W r x y z 59)) +
    sign (W (twice r) x y z 1) + sign (W (twice r) x y z 5) -
    sign (W (twice r) x y z 63) - sign (W (twice r) x y z 59) = 0 := by
  have neg (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> rfl
  simp only [balanced, beq_iff_eq] at hb
  have h₁ := neg (W (twice r) x y z 63)
  have h₂ := neg (W (twice r) x y z 59)
  unfold sign
  omega

end ECPoints.Dyadic
