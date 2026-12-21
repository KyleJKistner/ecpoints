import Selmer.Exposure
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Repeated rational primes in conditional copies

At a position the baseline and the second draw may be different markings
over the same prime. We charge the entire fibre of the rational prime.
For a cell containing at least n markings, with at most J per prime, the
one-step cost is at most J/n even after revealing the baseline.

The all-position estimate uses the original two-copy atom weights. A bad
event may depend on completed outcomes. It is charged once by a union
bound, never used to change the sampling law.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Repeats

open scoped Classical
open Exposure

section Fibres

variable {A : Type*} [Fintype A] (q : A → ℕ)

/-- All markings lying over the same rational prime. -/
def multiplicity (p : ℕ) := Fintype.card {x // q x = p}

/-- A bound for unconditioned markings survives any restriction. -/
theorem restricted (P : A → Prop) [DecidablePred P] (p : ℕ) :
    multiplicity (fun x : Subtype P => q x.val) p ≤ multiplicity q p := by
  apply Fintype.card_le_of_injective (fun x => ⟨x.val.val, x.property⟩)
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun t : {x // q x = p} => t.val) h))

theorem cell_cost (p : ℕ) {J n : ℕ} (hn : 0 < n) (large : n ≤ Fintype.card A)
    (few : multiplicity q p ≤ J) :
    uniform (fun x => if q x = p then 1 else 0) ≤ (J : ℚ) / n := by
  rw [uniform, Finset.sum_boole]
  rw [multiplicity, Fintype.card_subtype] at few
  exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr few)
    (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr large)

end Fibres

section Positions

variable {ι : Type*} {X L : ι → Type*} (v : ∀ i, X i → L i) (q : ∀ i, X i → ℕ)
  {n J : ℕ}

/-- Distinct markings count as a repeat whenever they have the same prime. -/
def same (i : ι) (z : Outcome v) : Prop :=
  q i (z.2.2 i).val = q i (z.2.1 i).val

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (L i)]

def Good (n J : ℕ) (a : ∀ i, L i) (i : ι) : Prop :=
  n ≤ Fintype.card (Cell v a i) ∧
    ∀ p, multiplicity (fun t : Cell v a i => q i t.val) p ≤ J

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (L i)]

/-- Unnormalized outcome mass. -/
def prob (E : Outcome v → Prop) : ℚ := ∑ z, if E z then weight v z else 0

theorem prob_le_one (E : Outcome v → Prop) : prob v E ≤ 1 := by
  refine le_trans (Finset.sum_le_sum ?_) (weight_le_one v)
  intro z _
  split
  · exact le_rfl
  · exact weight_nonneg v z

/-- Cost along a past event. The event can use the whole first copy and
any already revealed subset of the second. The positive-mass assumption
needed to divide by the history probability is unnecessary here. -/
theorem one_step (hn : 0 < n) {S : Finset ι} {i : ι} (hi : i ∉ S)
    (H : Outcome v → Prop) (past : ∀ a b, Past S (fun x => H ⟨a,b,x⟩))
    (safe : ∀ z, H z → Good v q n J z.1 i) :
    prob v (fun z => H z ∧ same v q i z) ≤ prob v H * ((J : ℚ) / n) := by
  let F : (a : ∀ j, L j) → Sample v a × Sample v a → Cell v a i → ℚ :=
    fun a x t => if H ⟨a,x⟩ ∧ q i t.val = q i (x.1 i).val then 1 else 0
  have measurable : ∀ a b, Past S (fun x => F a (b,x)) := by
    intro a b x y h
    have e : H ⟨a,b,x⟩ = H ⟨a,b,y⟩ := past a b x y h
    simp only [F, e]
  have eq : prob v (fun z => H z ∧ same v q i z) =
      ∑ z : Outcome v, weight v z * uniform (F z.1 z.2) := by
    rw [weighted, ← copies_exposure v (fun _ => S) (fun _ => i) (fun _ => hi) F measurable]
    rw [← weighted v (fun z => F z.1 z.2 (z.2.2 i))]
    apply Fintype.sum_congr
    intro z
    by_cases hz : H z <;> by_cases hs : same v q i z <;> simp [F, hz, same] at hs ⊢
  rw [eq, prob, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z _
  by_cases h : H z
  · rw [if_pos h]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg v z)
    obtain ⟨large,few⟩ := safe z h
    simp only [F, h, true_and]
    exact cell_cost (fun t : Cell v z.1 i => q i t.val) _ hn large (few _)
  · simp [F, h, uniform]

/-- It suffices for the label tuple to specify a large enough cell. -/
theorem good_repeat (hn : 0 < n) (i : ι) :
    prob v (fun z => Good v q n J z.1 i ∧ same v q i z) ≤ (J : ℚ) / n := by
  refine le_trans (one_step v q hn (S := ∅) (i := i) (by simp)
    (fun z => Good v q n J z.1 i) (fun _ _ _ _ _ => rfl) (fun _ h => h)) ?_
  exact mul_le_of_le_one_left (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (prob_le_one v _)

private theorem cover {E : Outcome v → Prop} (bad : Outcome v → Prop)
    (A : ι → Outcome v → Prop) (h : ∀ z, E z → bad z ∨ ∃ i, A i z) :
    prob v E ≤ prob v bad + ∑ i, prob v (A i) := by
  unfold prob
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  have hb : 0 ≤ if bad z then weight v z else 0 := by
    split
    · exact weight_nonneg v z
    · exact le_rfl
  have ha : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ if A i z then weight v z else 0 := by
    intro i _
    split
    · exact weight_nonneg v z
    · exact le_rfl
  split
  · rename_i hz
    rcases h z hz with hb' | ⟨i,hi⟩
    · rw [if_pos hb']
      exact le_add_of_nonneg_right (Finset.sum_nonneg ha)
    · refine le_trans ?_ (le_add_of_nonneg_left hb)
      simpa only [if_pos hi] using Finset.single_le_sum ha (Finset.mem_univ i)
  · exact add_nonneg hb (Finset.sum_nonneg ha)

/-- Charge all exceptional paths once and all good-cell repeats by a
union over positions. The hypotheses on cell size and multiplicity are
required only on paths outside the exceptional event. -/
theorem with_exceptions (hn : 0 < n) (bad : Outcome v → Prop)
    (safe : ∀ z, ¬bad z → ∀ i, Good v q n J z.1 i) :
    prob v (fun z => bad z ∨ ∃ i, same v q i z) ≤
      prob v bad + Fintype.card ι * ((J : ℚ) / n) := by
  refine le_trans (cover v bad (fun i z => Good v q n J z.1 i ∧ same v q i z) ?_) ?_
  · intro z hz
    by_cases hb : bad z
    · exact Or.inl hb
    obtain ⟨i,hi⟩ := hz.resolve_left hb
    exact Or.inr ⟨i,safe z hb i,hi⟩
  · apply add_le_add le_rfl
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun i _ => good_repeat v q hn i)

/-- When all nonempty cells satisfy the bounds there is no exceptional
cost. Impossible labels and empty cells need no size hypothesis. -/
theorem any_repeat (hn : 0 < n)
    (safe : ∀ a i, Nonempty (Cell v a i) → Good v q n J a i) :
    prob v (fun z => ∃ i, same v q i z) ≤ Fintype.card ι * ((J : ℚ) / n) := by
  have h := with_exceptions v q hn (fun _ => False) (J := J)
    (fun z _ i => safe z.1 i ⟨z.2.1 i⟩)
  have empty : prob v (fun _ => False) = 0 := by simp [prob]
  simpa only [false_or, empty, zero_add] using h

end Positions

section Mixture

variable {D : Type*} [Fintype D] {I : D → Type*} [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)]
  {X L : (d : D) → I d → Type*} [∀ d i, Fintype (X d i)]
  [∀ d i, Fintype (L d i)] [∀ d i, DecidableEq (L d i)]
  (ρ : D → ℚ) (v : ∀ d i, X d i → L d i)

/-- The same atom weights as in the paired retained boxes. -/
def boxMass (E : (Σ d, Outcome (v d)) → Prop) : ℚ :=
  ∑ z, if E z then ρ z.1 * weight (v z.1) z.2 else 0

theorem box_sum (E : (Σ d, Outcome (v d)) → Prop) :
    boxMass ρ v E = ∑ d, ρ d * prob (v d) (fun z => E ⟨d,z⟩) := by
  rw [boxMass, Fintype.sum_sigma]
  simp only [prob, Finset.mul_sum, mul_ite, mul_zero]

/-- A single bound for the retained mixture. The exceptional event is
charged at its original mass across all boxes. -/
theorem retained (q : ∀ d i, X d i → ℕ) (hρ : ∀ d, 0 ≤ ρ d) (total : ∑ d, ρ d ≤ 1)
    {n J K : ℕ} (hn : 0 < n) (cap : ∀ d, Fintype.card (I d) ≤ K)
    (bad : (Σ d, Outcome (v d)) → Prop)
    (safe : ∀ z, ¬bad z → ∀ i, Good (v z.1) (q z.1) n J z.2.1 i) :
    boxMass ρ v (fun z => bad z ∨ ∃ i, same (v z.1) (q z.1) i z.2) ≤
      boxMass ρ v bad + K * ((J : ℚ) / n) := by
  rw [box_sum, box_sum]
  have nn : 0 ≤ (J : ℚ) / n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg K) nn) total))
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hρ d)
  refine (with_exceptions (v d) (q d) hn (fun z => bad ⟨d,z⟩)
    (fun z => safe ⟨d,z⟩)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap d)) nn)

end Mixture

end Selmer.Repeats

#print axioms Selmer.Repeats.restricted
#print axioms Selmer.Repeats.cell_cost
#print axioms Selmer.Repeats.one_step
#print axioms Selmer.Repeats.good_repeat
#print axioms Selmer.Repeats.with_exceptions
#print axioms Selmer.Repeats.any_repeat
#print axioms Selmer.Repeats.retained
