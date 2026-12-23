import MRField.Level

/-!
# Scalar pairings on a divisible parameter module

A bounded right radical stabilizes. This only uses balance, the two
transition identities and surjectivity of the parameter.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4900
namespace MRScout.Tower
open MRField Function
open scoped Classical
variable {M Z : Type} [AddCommGroup M] [AddCommGroup Z] {D : AddMonoid.End M}

structure Family (D : AddMonoid.End M) (Z : Type) [AddCommGroup Z] where
  onto : Surjective D
  b : ℕ → M → M → Z
  left (r : ℕ) (x y z : M) : (D^r) x = 0 → (D^r) y = 0 → (D^r) z = 0 →
    b r (x+y) z = b r x z + b r y z
  right (r : ℕ) (x y z : M) : (D^r) x = 0 → (D^r) y = 0 → (D^r) z = 0 →
    b r x (y+z) = b r x y + b r x z
  balance (r : ℕ) (x y : M) : (D^r) x = 0 → (D^r) y = 0 → b r (D x) y = b r x (D y)
  step (r : ℕ) (x y : M) : (D^(r+1)) x = 0 → (D^r) y = 0 → b (r+1) x y = b r (D x) y

variable (P : Family D Z) {r s c : ℕ}

theorem up {x : M} (h : r ≤ s) (hx : (D^r) x = 0) : (D^s) x = 0 :=
  level.mono D h (show x ∈ level D r from hx)

theorem down {x : M} (hx : (D^(r+s)) x = 0) : (D^r) ((D^s) x) = 0 :=
  by rw [← end_mul,← pow_add,hx]

theorem shift {x : M} (hx : (D^r) x = 0) : (D^r) (D x) = 0 := by
  rw [← end_mul,← pow_succ,pow_succ' D r,end_mul,hx,map_zero]

theorem zero_left (y : M) (hy : (D^r) y = 0) : P.b r 0 y = 0 := by
  have e := P.left r 0 0 y (map_zero _) (map_zero _) hy
  rw [zero_add] at e
  exact add_left_cancel ((add_zero _).trans e).symm

theorem zero_right (x : M) (hx : (D^r) x = 0) : P.b r x 0 = 0 := by
  have e := P.right r x 0 0 hx (map_zero _) (map_zero _)
  rw [zero_add] at e
  exact add_left_cancel ((add_zero _).trans e).symm

theorem back (x y : M) (hx : (D^r) x = 0) (hy : (D^(r+1)) y = 0) :
    P.b (r+1) x y = P.b r x (D y) := by
  obtain ⟨w,rfl⟩ := P.onto x
  have hw : (D^(r+1)) w = 0 := by rw [pow_succ,end_mul,hx]
  rw [P.balance _ _ _ hw hy,P.step r w _ hw (by rw [← end_mul,← pow_succ,hy])]

theorem forward (x y : M) (hx : (D^(r+s)) x = 0) (hy : (D^r) y = 0) :
    P.b (r+s) x y = P.b r ((D^s) x) y := by
  induction s generalizing x with
  | zero => rw [Nat.add_zero,pow_zero,AddMonoid.End.one_apply]
  | succ s ih =>
    rw [← Nat.add_assoc] at hx ⊢
    rw [P.step _ _ _ hx (up (Nat.le_add_right r s) hy),pow_succ D s,end_mul]
    exact ih _ (by rw [← end_mul,← pow_succ,hx])

theorem reverse (x y : M) (hx : (D^r) x = 0) (hy : (D^(r+s)) y = 0) :
    P.b (r+s) x y = P.b r x ((D^s) y) := by
  induction s generalizing y with
  | zero => rw [Nat.add_zero,pow_zero,AddMonoid.End.one_apply]
  | succ s ih =>
    rw [← Nat.add_assoc] at hy ⊢
    rw [back P _ _ (up (Nat.le_add_right r s) hx) hy,pow_succ D s,end_mul]
    exact ih _ (by rw [← end_mul,← pow_succ,hy])

def rad (r : ℕ) : AddSubgroup M where
  carrier := {y | (D^r) y = 0 ∧ ∀ x, (D^r) x = 0 → P.b r x y = 0}
  zero_mem' := ⟨map_zero _,fun _ => zero_right P _⟩
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    refine ⟨by rw [map_add,hx,hy,add_zero],fun z hz => ?_⟩
    rw [P.right r z x y hz hx hy,ex z hz,ey z hz,add_zero]
  neg_mem' := by
    rintro y ⟨hy,ey⟩
    have hn : (D^r) (-y) = 0 := by rw [map_neg,hy,neg_zero]
    refine ⟨hn,fun z hz => ?_⟩
    have e := P.right r z y (-y) hz hy hn
    rwa [ey _ hz,zero_add,add_neg_cancel,zero_right P _ hz,eq_comm] at e

theorem mem {y : M} : y ∈ rad P r ↔
    (D^r) y = 0 ∧ ∀ x, (D^r) x = 0 → P.b r x y = 0 := Iff.rfl

theorem invariant {y : M} (hy : y ∈ rad P r) : D y ∈ rad P r := by
  obtain ⟨ky,ey⟩ := (mem P).mp hy
  exact ⟨shift ky,fun x hx => (P.balance r x y hx ky).symm.trans (ey _ (shift hx))⟩

theorem nested (h : r ≤ s) : rad P r ≤ rad P s := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  intro y hy
  obtain ⟨ky,ey⟩ := (mem P).mp hy
  exact ⟨up h ky,fun x hx => (forward P _ _ hx ky).trans (ey _ (down hx))⟩

def Bounded (c : ℕ) : Prop := ∀ r, rad P r ≤ level D c

theorem stabilize (bound : Bounded P c) (h : c ≤ r) : rad P r = rad P c := by
  refine le_antisymm ?_ (nested P h)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  intro y hy
  have ky : (D^c) y = 0 := bound _ hy
  refine ⟨ky,fun x hx => ?_⟩
  obtain ⟨z,rfl⟩ := level.surj D l P.onto x
  have kz : (D^(c+l)) z = 0 := by rw [pow_add,end_mul,hx]
  rw [← forward P _ _ kz ky]
  exact ((mem P).mp hy).2 _ kz

end MRScout.Tower
#print axioms MRScout.Tower.stabilize
