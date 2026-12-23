import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Abel

/-!
# Re-anchoring alternating differences

An abstract version of the linear-relation computation in the slot lemma.
Values can be functions on any group, and no division in the target is
required. One can apply the identity before reducing a divided difference.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Differences

variable {ι α M : Type} [DecidableEq ι] [AddCommGroup M]

def one (a : ι → α) (i : ι) (f : (ι → α) → M) (x : ι → α) : M :=
  f x - f (Function.update x i (a i))

def delta (a : ι → α) : List ι → ((ι → α) → M) → (ι → α) → M
  | [], f => f
  | i :: l, f => delta a l (one a i f)

theorem one_comm (a b : ι → α) {i j : ι} (hne : i ≠ j) (f : (ι → α) → M) :
    one a i (one b j f) = one b j (one a i f) := by
  funext x
  simp only [one, Function.update_comm hne]
  abel

theorem absorb (a b : ι → α) (i : ι) (f : (ι → α) → M) :
    one a i (one b i f) = one a i f := by
  funext x
  simp only [one, Function.update_idem]
  abel

theorem move (a b : ι → α) {i : ι} (l : List ι) (hi : i ∉ l) (f : (ι → α) → M) :
    one a i (delta b l f) = delta b l (one a i f) := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [delta, ih hi.2, one_comm a b hi.1, delta]

/-- Taking a new mixed difference of a function of upper alternatives
eliminates the previous anchors, with no factor of 2 or factorial. -/
theorem reanchor (a b : ι → α) (l : List ι) (hl : l.Nodup) (f : (ι → α) → M) :
    delta a l (delta b l f) = delta a l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [delta, delta, move a b l hi, absorb, ih hl, delta]

def Misses (i : ι) (f : (ι → α) → M) : Prop :=
  ∀ x t, f (Function.update x i t) = f x

theorem annihilate (a : ι → α) (l : List ι) (f : (ι → α) → M)
    {i : ι} (hi : i ∈ l) (hf : Misses i f) : delta a l f = 0 := by
  have vanish (l : List ι) : delta (M := M) a l 0 = 0 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have e : one (M := M) a j 0 = 0 := by funext x; simp [one]
      rw [delta, e, ih]
  induction l generalizing f with
  | nil => simp at hi
  | cons j l ih =>
    by_cases e : i = j
    · subst j
      have eq : one a i f = 0 := by funext x; simp [one, hf x]
      rw [delta, eq, vanish]
    · rw [delta]
      apply ih _ ((List.mem_cons.mp hi).resolve_left e)
      intro x t
      simp only [one, Function.update_comm e, hf _]

/-- A recursive specification of all corners. -/
def corners (a : ι → α) (x : ι → α) : List ι → Set (ι → α)
  | [] => {x}
  | i :: l => corners a x l ∪ {z | ∃ y ∈ corners a x l, z = Function.update y i (a i)}

theorem delta_on_corners (a x : ι → α) (l : List ι) (f g : (ι → α) → M)
    (h : ∀ z ∈ corners a x l, f z = g z) : delta a l f x = delta a l g x := by
  induction l generalizing f g with
  | nil => exact h x rfl
  | cons i l ih =>
    rw [delta, delta]
    apply ih
    intro y hy
    exact congrArg₂ (fun u v : M => u - v) (h y (.inl hy))
      (h _ (.inr ⟨y,hy,rfl⟩))

theorem delta_add (a : ι → α) (l : List ι) (f g : (ι → α) → M) :
    delta a l (f + g) = delta a l f + delta a l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    have e : one a i (f + g) = one a i f + one a i g := by
      funext x
      simp only [one, Pi.add_apply]
      abel
    rw [delta, e, ih, delta, delta]

/-- A relation valid only on the selected corners is sufficient. Terms
of the relation may omit different coordinates. -/
theorem from_local_relation (a b x : ι → α) (l : List ι) (hl : l.Nodup)
    (f : (ι → α) → M) (terms : List ((ι → α) → M))
    (hm : ∀ t ∈ terms, ∃ i ∈ l, Misses i t)
    (h : ∀ z ∈ corners a x l, delta b l f z = terms.sum z) :
    delta a l f x = 0 := by
  have van (u : List ((ι → α) → M)) (h' : ∀ t ∈ u, ∃ i ∈ l, Misses i t) :
      delta a l u.sum = 0 := by
    induction u with
    | nil =>
      have hh := delta_add (M := M) a l 0 0
      rw [zero_add] at hh
      exact (add_left_cancel (show delta (M := M) a l 0 + delta a l 0 =
          delta a l 0 + 0 by simpa only [add_zero] using hh.symm))
    | cons t u ih =>
      obtain ⟨i,hi,ht⟩ := h' t (by simp)
      rw [List.sum_cons, delta_add, annihilate a l t hi ht, zero_add]
      exact ih fun t hmem => h' t (by simp [hmem])
  rw [← reanchor a b l hl f, delta_on_corners a x l _ _ h, van terms hm]
  rfl

end MRChecks.Differences
#print axioms MRChecks.Differences.from_local_relation
