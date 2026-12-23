import MRField.Marking

/-!
# Finite relative frequencies
-/
noncomputable section
set_option autoImplicit false
namespace MRField
namespace fraction
open scoped Classical
variable {α β : Type} {s : Set α} {P Q : α → Prop}

theorem nonneg (s : Set α) (P : α → Prop) : 0 ≤ fraction s P := by
  unfold fraction
  positivity

theorem mono (hs : s.Finite) (h : ∀ i ∈ s, P i → Q i) : fraction s P ≤ fraction s Q := by
  unfold fraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  exact Set.ncard_le_ncard (fun i hi => ⟨hi.1,h i hi.1 hi.2⟩) (hs.sep Q)

theorem union (s : Set α) (P Q : α → Prop) :
    fraction s (fun i => P i ∨ Q i) ≤ fraction s P + fraction s Q := by
  have he : {i ∈ s | P i ∨ Q i} = {i ∈ s | P i} ∪ {i ∈ s | Q i} := by
    ext
    simp only [Set.mem_ofPred_eq,Set.mem_union,and_or_left]
  unfold fraction
  rw [he,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_union_le _ _

theorem cover (hs : s.Finite) (T : Finset β) (U : β → α → Prop) :
    fraction s (fun i => ∃ b ∈ T, U b i) ≤ ∑ b ∈ T, fraction s (U b) := by
  induction T using Finset.induction_on with
  | empty => simp [fraction]
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (mono hs (Q := fun i => U a i ∨ ∃ b ∈ T, U b i) ?_)
      ((union s _ _).trans (add_le_add le_rfl ih))
    rintro i _ ⟨b,hb,hi⟩
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact .inl hi
    exact .inr ⟨b,h,hi⟩

theorem compl (hs : s.Finite) (hn : s.Nonempty) (P : α → Prop) :
    fraction s (fun i => ¬P i) = 1 - fraction s P := by
  have hd : Disjoint {i ∈ s | ¬P i} {i ∈ s | P i} :=
    Set.disjoint_left.mpr fun _ h g => h.2 g.2
  have he : {i ∈ s | ¬P i} ∪ {i ∈ s | P i} = s := by
    ext i
    simp only [Set.mem_union,Set.mem_ofPred_eq]
    tauto
  have hpos : (s.ncard : ℝ) ≠ 0 := by exact_mod_cast ((Set.ncard_pos hs).mpr hn).ne'
  unfold fraction
  rw [eq_sub_iff_add_eq,← add_div,← Nat.cast_add,
    ← Set.ncard_union_eq hd (hs.sep _) (hs.sep _),he,div_self hpos]

end fraction
end MRField
