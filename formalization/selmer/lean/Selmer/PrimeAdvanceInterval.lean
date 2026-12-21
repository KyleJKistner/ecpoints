import Selmer.PrimeAdvanceScalar
import Selmer.Repeats

/-!
# Raw endpoint counts and omissions

The upper population is the disjoint union of the lower population,
all marked degree-one primes in the interval, and the remaining
interval primes. A missing Frobenius value contributes to the base
count but not to a conjugacy class. Its value at an exposed mark need
not agree with the chosen lift used to impose the local condition.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.PrimeWindow
open Fintype ClassCounts Selection.Model Repeats
open scoped Classical

section Counting
variable {X Y Z V G : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Group V] [Fintype V] [Group G]

def Class (s : V) (x : Option V) : Prop := ∃ h, some (h * s * h⁻¹) = x

def total (f : X → Option V) (s : V) : ℕ := card {x // Class s (f x)}

def estimate (f : X → Option V) (R : ℚ) : Prop :=
  ∀ s, |(total f s : ℚ) - card X * ((card (Conjugates s) : ℚ) / card V)| ≤ R

omit [Fintype V] in
theorem add_total (f : X ⊕ Y → Option V) (s : V) :
    total f s = total (fun x => f (.inl x)) s + total (fun y => f (.inr y)) s := by
  simp only [total, card_subtype]
  simpa only [Finset.sum_boole,Nat.cast_id] using (Fintype.sum_sum_type (fun i => if Class s (f i) then (1 : ℕ) else 0))

variable (τ : G →* V) (g : Y → G) (live : Y → Prop)

theorem interval_class (f : Y → Option V)
    (agree : ∀ y, live y → f y = some (τ (g y))) (s : V) :
    ∃ d, total f s = card (Retained τ g live s) + d ∧ d ≤ card {y // ¬live y} := by
  let h := fun y => Class s (f y)
  let r := fun y => live y ∧ ∃ x, x * s * x⁻¹ = τ (g y)
  have eq (y) : live y → (h y ↔ r y) := by
    intro hy
    simp only [h, r, Class, agree y hy, Option.some.injEq, hy, true_and]
  have le : card (Retained τ g live s) ≤ total f s :=
    card_subtype_mono _ _ (fun y hy => (eq y hy.1).mpr hy)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  refine ⟨d,hd,?_⟩
  apply Nat.le_of_add_le_add_left (a := card (Retained τ g live s))
  rw [← hd,total,card_subtype,card_subtype,card_subtype]
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro y hy
  rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter]
  by_cases hl : live y
  · exact Or.inl ⟨Finset.mem_univ _, (eq y hl).mp (Finset.mem_filter.mp hy).2⟩
  · exact Or.inr ⟨Finset.mem_univ _,hl⟩

/-- Recover both the exact integer increment and the common loss budget
from a pair of estimates on the nested unfiltered populations. -/
theorem endpoints (f : X ⊕ Y ⊕ Z → Option V) (I : Interval)
    (hi : I.hi = card (X ⊕ Y ⊕ Z)) (lo : I.lo = card X)
    (agree : ∀ y, live y → f (.inr (.inl y)) = some (τ (g y)))
    (high : estimate f I.upper) (low : estimate (fun x => f (.inl x)) I.lower)
    (loss : (card {y // ¬live y} : ℚ) + card Z ≤ I.loss) :
    Endpoints τ g live I := by
  intro s
  obtain ⟨d,hd,hbound⟩ := interval_class τ g live (fun y => f (.inr (.inl y))) agree s
  let b := total (fun z : Z => f (.inr (.inr z))) s
  have hz : b ≤ card Z := card_subtype_le _
  refine ⟨total f s,total (fun x : X => f (.inl x)) s,d + b,
    by rw [hi]; exact high s,by rw [lo]; exact low s,?_,?_⟩
  · rw [add_total,add_total (fun t : Y ⊕ Z => f (.inr t)), hd]
    simp only [b, Nat.add_assoc]
  · rw [Nat.cast_add]
    exact (add_le_add (Nat.cast_le.mpr hbound) (Nat.cast_le.mpr hz)).trans loss

end Counting

section Deletion
variable {Y Z : Type} [Fintype Y] [Fintype Z]
  {P A : Finset ℕ} {J R : ℕ}

theorem fibres (q : Y → ℕ) (into : ∀ y, q y ∈ P) (few : ∀ p, multiplicity q p ≤ J) :
    card Y ≤ P.card * J := by
  have e := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := q) (t := P)
    (fun y _ => into y) (fun _ => 1 : Y → ℕ)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at e
  rw [← e,← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro p _
  simpa only [multiplicity,card_subtype] using few p

/-- The population omitted entirely is over the fixed primes or over
integers p with p² ≤ R² (higher residue degree). Inactive degree-one
marks are over P. No estimate for a selected class is assumed. -/
theorem deletion (q : Y → ℕ) (r : Z → ℕ) (live : Y → Prop)
    (hq : ∀ p, multiplicity q p ≤ J) (hr : ∀ p, multiplicity r p ≤ J)
    (seen : ∀ y, ¬live y → q y ∈ P)
    (omitZ : ∀ z, r z ∈ A ∨ (r z)^2 ≤ R^2) :
    card {y // ¬live y} + card Z ≤ (P.card + A.card + R + 1) * J := by
  have hy := fibres (fun y : {y // ¬live y} => q y.val)
    (fun y => seen y.val y.property) (fun p =>
      (restricted q (fun y => ¬live y) p).trans (hq p))
  have hz : ∀ z, r z ∈ A ∪ Finset.range (R+1) := by
    intro z
    rw [Finset.mem_union,Finset.mem_range]
    exact (omitZ z).imp_right fun h => Nat.lt_succ_of_le
      (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) h)
  have hv := fibres r hz hr
  have h := Finset.card_union_le A (Finset.range (R+1))
  rw [Finset.card_range] at h
  apply (Nat.add_le_add hy (hv.trans (Nat.mul_le_mul_right J h))).trans
  rw [← Nat.add_mul,Nat.add_assoc,Nat.add_assoc]

end Deletion
end Selmer.PrimeWindow
#print axioms Selmer.PrimeWindow.endpoints
#print axioms Selmer.PrimeWindow.deletion
