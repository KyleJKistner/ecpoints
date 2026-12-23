import MRField.Release.ScoutAction

/-!
# The last coefficient of the scalar pairing

The two defect powers need only add up to the length difference.
Both sides of the comparison take values in the same additive group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace MRScout.Descend
open MRField MRScout.Tower MRScout.Reduction
variable {M N Z : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z]
    {D : AddMonoid.End M} {F : AddMonoid.End N} {c : ℕ} {P : Family D Z}
    (f : Cover P F c) {r s : ℕ}

theorem back (x : M) (y : N) (hx : (D^r) x = 0) (hy : (F^(r+1)) y = 0) :
    value f (r+1) x y = value f r x (F y) := by
  obtain ⟨w,rfl⟩ := P.onto x
  have hw : (D^(r+1)) w = 0 := by rw [pow_succ,end_mul,hx]
  rw [balance f _ _ hw hy,step f w _ hw (by rw [← end_mul,← pow_succ,hy])]

theorem forward (x : M) (y : N) (hx : (D^(r+s)) x = 0) (hy : (F^r) y = 0) :
    value f (r+s) x y = value f r ((D^s) x) y := by
  induction s generalizing x with
  | zero => rw [Nat.add_zero,pow_zero,AddMonoid.End.one_apply]
  | succ s ih =>
    rw [← Nat.add_assoc] at hx ⊢
    rw [step f _ _ hx (up (Nat.le_add_right r s) hy),pow_succ D s,end_mul]
    exact ih _ (by rw [← end_mul,← pow_succ,hx])

theorem reverse (x : M) (y : N) (hx : (D^r) x = 0) (hy : (F^(r+s)) y = 0) :
    value f (r+s) x y = value f r x ((F^s) y) := by
  induction s generalizing y with
  | zero => rw [Nat.add_zero,pow_zero,AddMonoid.End.one_apply]
  | succ s ih =>
    rw [← Nat.add_assoc] at hy ⊢
    rw [back f _ _ (up (Nat.le_add_right r s) hx) hy,pow_succ F s,end_mul]
    exact ih _ (by rw [← end_mul,← pow_succ,hy])

theorem split {n : ℕ} (i j : ℕ) (hij : i+j=n) (x : M) (y : N)
    (hx : (D^(r+n)) x = 0) (hy : (F^(r+n)) y = 0) :
    value f (r+n) ((D^i) x) ((F^j) y) = value f r ((D^n) x) ((F^n) y) := by
  subst n
  rw [← Nat.add_assoc] at hy
  have hu : (D^(r+i+j)) ((D^i) x) = 0 := by
    rw [← end_mul, ← pow_add]
    exact up (by omega) hx
  rw [← Nat.add_assoc, forward f _ _ hu (down hy),
    ← end_mul, ← pow_add, Nat.add_comm j i, reverse f _ _ (down hx) (down hy),
    ← end_mul, ← pow_add]

end MRScout.Descend
#print axioms MRScout.Descend.split
