import Selmer.FrameArithmetic

/-!
# A first division point in the augmentation model

On the zero-sum tuples of geometric points the cyclotomic root rotates
the entries. Take the difference of the zeroth vector and its translate.
The geometric-series factor of p by the root minus one carries this
difference to the diagonal on points killed by p.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic

variable {J k : Type*} [CommRing J] [StarRing J] [Field k] {p : ℕ} [NeZero p]

structure Augment (C : Cyclo.Data J k p) (E A : Type*) [AddCommGroup E] [AddCommGroup A]
    [Module C.order A] where
  coord : A →+ (Fin p → E)
  inj : Function.Injective coord
  sum_zero : ∀ a, ∑ i, coord a i = 0
  onto : ∀ y : Fin p → E, (∑ i, y i) = 0 → ∃ a, coord a = y
  root : ∀ a i, coord (C.rootInOrder • a) i = coord a (i+1)


namespace Augment
open Finset
variable {C : Cyclo.Data J k p} {E A : Type*} [AddCommGroup E] [AddCommGroup A]
    [Module C.order A] (U : Augment C E A)

def spike (x : E) (i : Fin p) : E := if i = 0 then x else 0

def diff (x : E) (i : Fin p) : E := spike x i - spike x (i+1)

omit [AddCommGroup A] in
theorem diff_zero (x : E) : (∑ i : Fin p, diff x i) = 0 := by
  unfold diff
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr ((Equiv.sum_comp (Equiv.addRight (1 : Fin p)) (spike x))).symm

def embed : E →+ A where
  toFun x := (U.onto _ (diff_zero x)).choose
  map_zero' := by
    apply U.inj
    rw [(U.onto _ (diff_zero 0)).choose_spec,map_zero]
    ext i
    simp [diff,spike]
  map_add' x y := by
    apply U.inj
    rw [(U.onto _ (diff_zero (x+y))).choose_spec,map_add,
      (U.onto _ (diff_zero x)).choose_spec,(U.onto _ (diff_zero y)).choose_spec]
    ext i
    simp only [diff,spike,Pi.add_apply]
    split_ifs <;> abel

theorem coord_embed (x : E) : U.coord (U.embed x) = diff x :=
  (U.onto _ (diff_zero x)).choose_spec

theorem equivariant (m : AddMonoid.End A) (l : AddMonoid.End E)
    (act : ∀ a i, U.coord (m a) i = l (U.coord a i)) (x : E) :
    m (U.embed x) = U.embed (l x) := by
  apply U.inj
  funext i
  rw [act,U.coord_embed,U.coord_embed]
  simp only [diff,spike,map_sub]
  split_ifs <;> simp

theorem rotate_pow (n : ℕ) (a : A) (i : Fin p) :
    U.coord (C.rootInOrder ^ n • a) i = U.coord a (i + (n : Fin p)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_smul,U.root,ih,Nat.cast_succ,add_assoc,add_comm (1 : Fin p)]

theorem telescope (n : ℕ) (x : E) (i : Fin p) :
    U.coord ((∑ j ∈ range n, C.rootInOrder ^ j) • U.embed x) i =
      spike x i - spike x (i + (n : Fin p)) := by
  rw [sum_smul,map_sum,sum_apply]
  have h := sum_range_sub' (fun j : ℕ => spike x (i + (j : Fin p))) n
  rw [Nat.cast_zero,add_zero] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [U.rotate_pow,U.coord_embed,diff,Nat.cast_add,Nat.cast_one,add_assoc]

omit [AddCommGroup A] in
theorem sum_spike (x : E) (i : Fin p) : (∑ j ∈ range p, spike x (i + (j : Fin p))) = x := by
  rw [sum_range]
  simp only [Fin.cast_val_eq_self]
  have h := Equiv.sum_comp (Equiv.addLeft i) (spike x)
  exact h.trans (by simp [spike])


def factor (C : Cyclo.Data J k p) : C.order :=
  -(∑ i ∈ range p, ∑ j ∈ range i, C.rootInOrder ^ j)

omit [NeZero p] in
theorem factor_mul (C : Cyclo.Data J k p) : C.uniformInOrder * factor C = (p : C.order) := by
  have h (n : ℕ) :
      C.uniformInOrder * (∑ j ∈ range n, C.rootInOrder ^ j) = C.rootInOrder ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih,pow_succ',Cyclo.Data.uniformInOrder,sub_mul,one_mul]
      abel
  rw [factor,mul_neg,mul_sum]
  simp only [h,sum_sub_distrib,C.sum_relation,sum_const,card_range,nsmul_eq_mul,mul_one]
  abel

theorem factor_apply (x : E) (i : Fin p) :
    U.coord (factor C • U.embed x) i = x - p • spike x i := by
  rw [factor,neg_smul,sum_smul,map_neg,map_sum,Pi.neg_apply,sum_apply]
  simp only [U.telescope,sum_sub_distrib,sum_const,card_range,sum_spike]
  abel

theorem first_factor :
    ∃ w : C.order, C.uniformInOrder * w = (p : C.order) ∧
      ∀ x : E, p • x = 0 → ∀ i, U.coord (w • U.embed x) i = x := by
  refine ⟨factor C, factor_mul C, ?_⟩
  intro x hx i
  rw [U.factor_apply,spike]
  split <;> simp [hx]

end Augment
end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.equivariant
#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.factor_mul
#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.factor_apply
#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.first_factor

