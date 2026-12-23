import MRField.Lifting

/-!
# Changing the coefficient lattice

The two comparison maps commute with the parameter. Their composite
on the target lattice is a power of the parameter. An inclusion in
either direction can be used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace LiftGap
variable {M U : Type} [AddCommGroup M] [AddCommGroup U]
  {D : AddMonoid.End M} {E : AddMonoid.End U}

theorem powers {f : U →+ M} (h : ∀ x, f (E x) = D (f x)) (n : ℕ) (x : U) :
    f ((E ^ n) x) = (D ^ n) (f x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ i hi => rw [pow_succ',pow_succ',end_mul,end_mul,h,hi]

structure Compare (D : AddMonoid.End M) (E : AddMonoid.End U) (l : ℕ) where
  into : U →+ M
  back : M →+ U
  fst : ∀ x, into (E x) = D (into x)
  snd : ∀ x, back (D x) = E (back x)
  recover : ∀ x, back (into x) = (E ^ l) x

theorem transfer {b N n l : ℕ} (h : digits D b ≤ digits D (N-1)) (c : Compare D E l)
    (hb : b+l ≤ n) (hn : n ≤ N) (x : U) (hx : (E ^ n) x = 0) :
    ∃ y, (E ^ (N-l)) y = 0 ∧ (E ^ (N-n+b)) y = (E ^ (b+l)) x := by
  have hv : (D ^ n) (c.into x) = 0 := by rw [← powers c.fst,hx,map_zero]
  obtain ⟨z,_,hz⟩ := at_level D h (by omega) hn (c.into x) hv
  have he : (E ^ (N-n+b)) (c.back z) = (E ^ (b+l)) x := by
    rw [← powers c.snd,hz,powers c.snd,c.recover,← end_mul,← pow_add]
  refine ⟨_,?_,he⟩
  rw [show N-l=n-(b+l)+(N-n+b) by omega,pow_add,end_mul,he,← end_mul,← pow_add,
    Nat.sub_add_cancel hb,hx]

end LiftGap
end MRField
#print axioms MRField.LiftGap.transfer
