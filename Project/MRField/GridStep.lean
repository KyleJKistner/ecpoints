import MRField.GridProbability

/-!
# Duplicating an entire direction of a rectangular product
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  {Ω : Type} [Fintype Ω] {V : Type}

variable {l : ℕ} [NeZero l] [∀ i, Nonempty (X i)]
  {P : (∀ i, X i) → Prop} {S : Finset I} {j : I}


abbrev Grid (X : I → Type) (l : ℕ) := ∀ i, Fin l → X i

def corner (S : Finset I) (z : Grid X l) (a : I → Fin l) (i : I) :=
  z i (if i ∈ S then a i else 0)

def full (P : (∀ i, X i) → Prop) (S : Finset I) (z : Grid X l) :=
  ∀ a : I → Fin l, P (corner S z a)

def singleAt (P : (∀ i, X i) → Prop) (S : Finset I) (z : Grid X l) (j : I)
    (x : X j) := full P S (update z j (fun _ => x))

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem one_axis (hj : j ∉ S) (z : Grid X l) (y : Fin l → X j) :
    full P S (update z j y) ↔ singleAt P S z j (y 0) := by
  have aux (a : I → Fin l) : corner S (update z j y) a =
      corner S (update z j (fun _ => y 0)) a := by
    funext i
    by_cases h : i = j
    · subst i
      simp [corner,hj]
    simp [corner,update_of_ne h]
  unfold full singleAt
  simp only [full,aux]

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem all_axis (z : Grid X l) (y : Fin l → X j) :
    full P (insert j S) (update z j y) ↔ ∀ b, singleAt P S z j (y b) := by
  constructor
  · intro h b a
    have hh := h (update a j b)
    convert hh using 1
    funext i
    by_cases he : i = j
    · subst i; simp [corner]
    simp [corner,he]
  · intro h a
    have hh := h (a j) a
    convert hh using 1
    funext i
    by_cases he : i = j
    · subst i; simp [corner]
    simp [corner,he]

theorem grow (hj : j ∉ S) :
    prob (full (l := l) P S) ^ l ≤ prob (full (l := l) P (insert j S)) := by
  rw [prob_resample j,prob_resample j (full P (insert j S))]
  have h₀ (z : Grid X l) : prob (fun y => full P S (update z j y)) =
      prob (singleAt P S z j) := by
    simp_rw [one_axis hj]
    exact prob_coord (X := fun _ : Fin l => X j) 0 _
  have h₁ (z : Grid X l) : prob (fun y => full P (insert j S) (update z j y)) =
      prob (singleAt P S z j)^l := by
    simp_rw [all_axis]
    exact prob_power l _
  simp_rw [h₀,h₁]
  exact expect_power _ _ (fun _ => prob_nonneg _)

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.grow
