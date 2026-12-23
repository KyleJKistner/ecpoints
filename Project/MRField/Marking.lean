import MRField.Cost
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Passing between conductor-ordered fields and marked fields
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {d X : ℕ}

theorem mark_iff (χ : Character k) :
    χ ∈ marks k d X ↔ χ.cut ∈ fields k d X := by
  change _ ↔ Cyclic _ _ ∧ _
  rw [Character.marked_cost]
  exact ⟨fun h => ⟨h.1 ▸ χ.property,h.2⟩,fun h => ⟨χ.degree.symm.trans h.1.2.2.2,h.2⟩⟩

theorem fiber (L : Ext k) (h : Cyclic d L) :
    {χ : Character k | χ.cut = L}.Finite ∧
    {χ : Character k | χ.cut = L}.ncard = Nat.totient d := by
  obtain ⟨ψ,rfl,rfl⟩ := Character.exists_primitive L h
  have he : {χ : Character k | χ.cut = ψ.cut} = ↑ψ.faithfulPowers :=
    Set.ext fun χ => (χ.eq ψ).trans Char.mem_faithfulPowers.symm
  rw [he,Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _,ψ.card_marks⟩

theorem mark_count {T : Set (Ext k)} (ht : T.Finite) (h : ∀ L ∈ T, Cyclic d L) :
    (Character.cut ⁻¹' T).ncard = T.ncard * Nat.totient d := by
  let s := fun L : Ext k => {χ : Character k | χ.cut = L}
  have hd : T.PairwiseDisjoint s := by
    intro L _ M _ hn
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => hn (Eq.trans (Eq.symm h₁) h₂)
  have hf : ∀ L ∈ T, (s L).Finite := fun L hL => (fiber L (h _ hL)).1
  have he : Character.cut ⁻¹' T = ⋃ L ∈ T, s L := by
    ext χ
    simp [s]
  rw [he,ht.ncard_biUnion hf hd, finsum_mem_eq_finite_toFinset_sum _ ht]
  rw [Finset.sum_congr (s₂ := ht.toFinset) (g := fun _ => Nat.totient d) rfl
      (fun L hL => (fiber L (h _ (ht.mem_toFinset.mp hL))).2),
      Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card T ht]

theorem marks_count (k : Type) [Field k] [NumberField k] (X : ℕ) (hd : d ≠ 0) :
    (marks k d X).ncard = (fields k d X).ncard * Nat.totient d := by
  rw [show marks k d X = Character.cut ⁻¹' fields k d X from Set.ext mark_iff]
  exact mark_count (fields_finite k X hd) fun _ h => h.1

def fraction {α : Type} (T : Set α) (P : α → Prop) : ℝ :=
  ({a ∈ T | P a}.ncard : ℝ) / T.ncard

theorem marking (P : Ext k → Prop) (X : ℕ) (hd : d ≠ 0) :
    fraction (marks k d X) (fun χ => P χ.cut) = fraction (fields k d X) P := by
  have he : {χ ∈ marks k d X | P χ.cut} = Character.cut ⁻¹' {L ∈ fields k d X | P L} :=
    Set.ext fun χ => and_congr_left' (mark_iff χ)
  have ht := (fields_finite k X hd).sep P
  unfold fraction
  rw [he,mark_count ht (d := d) (fun _ h => h.1.1),marks_count k X hd,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_right]
  exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)).ne'

end MRField
#print axioms MRField.marking
