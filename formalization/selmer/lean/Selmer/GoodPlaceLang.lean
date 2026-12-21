import Selmer.KummerPreimage

/-!
# Lang surjectivity on the primary part

No Frobenius eigenvalue hypotheses are needed. Given a solution in the
special fibre to (Fr - 1)y = x with x primary, sufficiently high isogeny
iterates of y lie in the finite fixed group. Two equal iterates with
large gap produce a primary solution. The argument does not divide by
the order of the rational points of the special fibre.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.GoodPlace

variable {B : Type*} [AddCommGroup B]

structure Fibre (B : Type*) [AddCommGroup B] where
  σ : AddMonoid.End B
  fr : AddMonoid.End B
  commute : ∀ x, fr (σ x) = σ (fr x)
  finite : Finite {x : B // fr x = x}
  lang : ∀ x, ∃ y, fr y - y = x

namespace Fibre
variable (C : Fibre B)

theorem iterates (n : ℕ) (x : B) : C.fr ((C.σ ^ n) x) = (C.σ ^ n) (C.fr x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    exact (C.commute _).trans (congrArg C.σ ih)

theorem subtract (n : ℕ) (x : B) :
    C.fr ((C.σ ^ n) x) - (C.σ ^ n) x = (C.σ ^ n) (C.fr x - x) := by
  rw [C.iterates,map_sub]

theorem higher {x : B} {n : ℕ} (h : (C.σ ^ n) x = 0) {m : ℕ} (le : n ≤ m) :
    (C.σ ^ m) x = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,pow_add]
  change (C.σ ^ d) ((C.σ ^ n) x) = 0
  rw [h,map_zero]

private theorem repeat_gap {Y : Type*} [Finite Y] (n : ℕ) (f : ℕ → Y) :
    ∃ a d : ℕ, n ≤ d ∧ f a = f (a+d) := by
  letI : Fintype Y := Fintype.ofFinite Y
  let g (i : Fin (Fintype.card Y + 1)) := f (i.val * (n+1))
  have ni : ¬ Function.Injective g := by
    intro inj
    have h := Fintype.card_le_of_injective g inj
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨a,b,e,ne⟩ := Function.not_injective_iff.mp ni
  have aux (i j : ℕ) (lt : i < j) (eq : f (i*(n+1)) = f (j*(n+1))) :
      ∃ a d : ℕ, n ≤ d ∧ f a = f (a+d) := by
    have h := Nat.mul_le_mul_right (n+1) (show i+1 ≤ j from lt)
    rw [Nat.add_mul,one_mul] at h
    exact ⟨i*(n+1),j*(n+1) - i*(n+1),by omega,
      by rw [Nat.add_sub_of_le (by omega : i*(n+1) ≤ j*(n+1))]; exact eq⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact aux a.val b.val h e
  · exact aux b.val a.val h e.symm

theorem primary_lang (x : B) {n : ℕ} (hx : (C.σ ^ n) x = 0) :
    ∃ y : B, C.fr y - y = x ∧ ∃ m : ℕ, (C.σ ^ m) y = 0 := by
  obtain ⟨b,hb⟩ := C.lang x
  let f (i : ℕ) : {z : B // C.fr z = z} :=
    ⟨(C.σ ^ (n+i)) b,sub_eq_zero.mp (by
      rw [C.subtract,hb]
      exact C.higher hx (Nat.le_add_right _ _))⟩
  letI : Finite {z : B // C.fr z = z} := C.finite
  obtain ⟨a,d,hd,e⟩ := repeat_gap n f
  refine ⟨b - (C.σ ^ d) b,?_,n+a,?_⟩
  · have h : C.fr ((C.σ ^ d) b) = (C.σ ^ d) b :=
      sub_eq_zero.mp (by rw [C.subtract,hb,C.higher hx hd])
    rw [map_sub,h,sub_sub_sub_cancel_right,hb]
  · rw [map_sub,sub_eq_zero]
    change (C.σ ^ (n+a)) b = (C.σ ^ (n+a) * C.σ ^ d) b
    rw [← pow_add,Nat.add_assoc]
    exact congrArg Subtype.val e

end Fibre
end Selmer.GoodPlace

#print axioms Selmer.GoodPlace.Fibre.primary_lang
