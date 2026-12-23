import MRField.Release.ScoutLatAdjoint

/-!
# Algebra of adjoints before imposing the projection equations

A uniformly bounded radical suffices for uniqueness of the adjoint
on the whole divisible primary module. Thus the quadratic identity
needs to be checked on the first operator only.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace QADuality
open MRField MRScout.Tower MRScout.Lattice
variable {M Z : Type} [AddCommGroup M] [AddCommGroup Z] {D : AddMonoid.End M}

/-- Paired endomorphisms of a tower, with no idempotence assumption. -/
structure Paired (J : Family D Z) (u v : AddMonoid.End M) : Prop where
  left : Commute u D
  right : Commute v D
  move (r : ℕ) (x y : M) : (D^r) x = 0 → (D^r) y = 0 →
    J.b r (u x) y = J.b r x (v y)

namespace Paired
variable {J : Family D Z} {u v w z : AddMonoid.End M} {r c l : ℕ}

theorem levelled (h : Commute u D) {x : M} (hx : (D^r) x = 0) : (D^r) (u x) = 0 := by
  rw [← end_mul,(h.pow_right r).symm.eq,end_mul,hx,map_zero]

theorem zero : Paired J 0 0 where
  left := Commute.zero_left _
  right := Commute.zero_left _
  move _ x y hx hy := (zero_left J y hy).trans (zero_right J x hx).symm

theorem one : Paired J 1 1 :=
  ⟨Commute.one_left _,Commute.one_left _,fun _ _ _ _ _ => rfl⟩

theorem parameter : Paired J D D :=
  ⟨Commute.refl _,Commute.refl _,J.balance⟩

theorem add (h : Paired J u v) (k : Paired J w z) : Paired J (u+w) (v+z) where
  left := h.left.add_left k.left
  right := h.right.add_left k.right
  move r x y hx hy := by
    change J.b r (u x + w x) y = J.b r x (v y + z y)
    rw [J.left _ _ _ _ (levelled h.left hx) (levelled k.left hx) hy,
      J.right _ _ _ _ hx (levelled h.right hy) (levelled k.right hy),
      h.move _ _ _ hx hy,k.move _ _ _ hx hy]

theorem neg (h : Paired J u v) : Paired J (-u) (-v) where
  left := h.left.neg_left
  right := h.right.neg_left
  move r x y hx hy := by
    change J.b r (-(u x)) y = J.b r x (-(v y))
    have h₁ := J.left r (-(u x)) (u x) y
      (by rw [map_neg,levelled h.left hx,neg_zero]) (levelled h.left hx) hy
    have h₂ := J.right r x (-(v y)) (v y) hx
      (by rw [map_neg,levelled h.right hy,neg_zero]) (levelled h.right hy)
    rw [neg_add_cancel,zero_left J _ hy,h.move _ _ _ hx hy] at h₁
    rw [neg_add_cancel,zero_right J _ hx] at h₂
    exact add_right_cancel (h₁.symm.trans h₂)

theorem mul (h : Paired J u v) (k : Paired J w z) : Paired J (u*w) (z*v) where
  left := h.left.mul_left k.left
  right := k.right.mul_left h.right
  move r _ _ hx hy :=
    (h.move r _ _ (levelled k.left hx) hy).trans (k.move r _ _ hx (levelled h.right hy))

theorem pow (h : Paired J u v) (l : ℕ) : Paired J (u^l) (v^l) := by
  induction l with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ l ih => rw [pow_succ u,pow_succ' v]; exact ih.mul h

theorem nat (n : ℕ) : Paired J n n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add one

theorem int (m : ℤ) : Paired J m m := by
  cases m with
  | ofNat n => simpa using (nat (J := J) n)
  | negSucc n => simpa using (nat (J := J) (n+1)).neg

theorem vanish (bd : Bounded J c) (ex : ∀ x, ∃ n : ℕ, (D^n) x = 0)
    (h : Paired J 0 v) : v = 0 := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨t,rfl⟩ := level.surj D c J.onto y
  obtain ⟨n,ht⟩ := ex t
  have rad : v t ∈ MRScout.Tower.rad J n := by
    refine ⟨levelled h.right ht,fun x hx => ?_⟩
    exact (h.move n x t hx ht).symm.trans (zero_left J t ht)
  exact (DFunLike.congr_fun (h.right.pow_right c).eq t).trans (bd n rad)

theorem unique (bd : Bounded J c) (ex : ∀ x, ∃ n : ℕ, (D^n) x = 0)
    (h : Paired J u v) (k : Paired J u z) : v = z := by
  have e := h.add k.neg
  rw [add_neg_cancel] at e
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg];exact vanish bd ex e)

/-- Scale need not be invertible on the divisible module. -/
theorem square (bd : Bounded J c) (ex : ∀ x, ∃ n : ℕ, (D^n) x = 0)
    (h : Paired J u v) (sq : u*u = D^l*u) : v*v = D^l*v := by
  have a := h.mul h
  have b := (parameter.pow l).mul h
  rw [sq] at a
  rw [(h.right.pow_right l).eq] at b
  exact unique bd ex a b

def projector (h : Paired J u v) (sq : u*u = D^l*u) : Projector D l :=
  ⟨u,fun x => DFunLike.congr_fun h.left.eq x,fun x => DFunLike.congr_fun sq x⟩

def dualProjector (bd : Bounded J c) (ex : ∀ x, ∃ n : ℕ, (D^n) x = 0)
    (h : Paired J u v) (sq : u*u = D^l*u) : Projector D l :=
  ⟨v,fun x => DFunLike.congr_fun h.right.eq x,fun x => DFunLike.congr_fun (h.square bd ex sq) x⟩

theorem adjoint (bd : Bounded J c) (ex : ∀ x, ∃ n : ℕ, (D^n) x = 0)
    (h : Paired J u v) (sq : u*u = D^l*u) :
    (h.projector sq).Adjoint (h.dualProjector bd ex sq) J := h.move

end Paired
end QADuality
#print axioms QADuality.Paired.mul
#print axioms QADuality.Paired.unique
#print axioms QADuality.Paired.square
#print axioms QADuality.Paired.adjoint
