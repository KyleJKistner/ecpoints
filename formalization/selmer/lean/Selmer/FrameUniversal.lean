import Selmer.FrameTuples

/-!
# Integer augmentation tuples test all point groups

For a fixed point y, multiplying the coordinates of an integer tuple by y
commutes with rotation. Evaluating differences of integral basis vectors
at the coordinates of an arbitrary tuple and summing recovers that tuple.
The argument works in groups with torsion.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic


variable {p : ℕ} {E : Type*} [NeZero p] [AddCommGroup E]

def integerEval (p : ℕ) (y : E) : Tuples p ℤ →+ Tuples p E where
  toFun n := ⟨fun j => n.val j • y,by
    change ∑ j, n.val j • y = 0
    rw [← Finset.sum_smul,show ∑ j, n.val j = 0 from n.property,zero_smul]⟩
  map_zero' := Subtype.ext (funext fun _ => zero_smul ℤ y)
  map_add' n m := Subtype.ext (funext fun j => add_smul (n.val j) (m.val j) y)

theorem integer_eval_rotate (y : E) (x : Tuples p ℤ) :
    integerEval p y (rotate p ℤ x) = rotate p E (integerEval p y x) := rfl

def spike (i : Fin p) : Tuples p ℤ :=
  ⟨fun j => (if j = i then 1 else 0) - (if j = 0 then 1 else 0),by
    change ∑ j : Fin p, ((if j = i then 1 else 0) - (if j = 0 then 1 else 0) : ℤ) = 0
    rw [Finset.sum_sub_distrib]
    simp⟩

theorem spike_eval (i j : Fin p) (y : E) : (integerEval p y (spike i)).val j =
    (if j = i then y else 0) - (if j = 0 then y else 0) := by
  change ((if j = i then 1 else 0) - (if j = 0 then 1 else 0) : ℤ) • y = _
  rw [sub_smul]
  split_ifs <;> simp

theorem tuple_decomposition (x : Tuples p E) :
    ∑ i, integerEval p (x.val i) (spike i) = x := by
  apply Subtype.ext
  change (normZero p E).subtype _ = x.val
  rw [map_sum]
  funext j
  rw [Finset.sum_apply]
  change ∑ i, (integerEval p (x.val i) (spike i)).val j = x.val j
  simp only [spike_eval,Finset.sum_sub_distrib]
  have hx : ∑ i, x.val i = 0 := x.property
  by_cases h : j = 0
  · subst j
    simp [hx]
  · simp [h]

theorem universal_zero (v : AddMonoid.End (Tuples p E))
    (kill : ∀ F : Tuples p ℤ →+ Tuples p E, (∀ x, F (rotate p ℤ x) = rotate p E (F x)) →
      ∀ x, v (F x) = 0) : v = 0 := by
  apply AddMonoidHom.ext
  intro x
  change v x = 0
  rw [← tuple_decomposition x,map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    kill (integerEval p (x.val i)) (integer_eval_rotate (x.val i)) (spike i)

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.tuple_decomposition
#print axioms Selmer.SwitchRing.Frame.Arithmetic.universal_zero
