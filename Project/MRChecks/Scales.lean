import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting compatible scales without any independence of the two blocks

Use the uniform counting measure on a finite family of orders. For the
second block, precomposition by a swap is a bijection of this family.
The scales here have disjoint growth intervals. The input scores are
sums of lengths from the two lists of lattices.
-/
set_option autoImplicit false
namespace MRChecks.Scales
open Finset

variable {W : Type} [Fintype W]

def total (f : W → ℕ) : ℕ := ∑ w, f w

theorem cross (a b : W → ℕ) (e : W ≃ W) (h : ∀ w, a w ≤ b (e w)) :
    total a ≤ total b := by
  unfold total
  exact (sum_le_sum (s := univ) fun w _ => h w).trans_eq (Equiv.sum_comp e b)

theorem telescope (L H : ℕ → W → ℕ) (M C : ℕ)
    (h : ∀ i < M, ∀ w, L i w ≤ H i w)
    (hcross : ∀ i, i+1 < M → total (H i) ≤ total (L (i+1)))
    (hcap : ∀ i < M, ∀ w, H i w ≤ C) :
    ∑ w, ∑ i ∈ range M, (H i w - L i w) ≤ Fintype.card W * C := by
  have sharp (m : ℕ) (hm : m < M) :
      ∑ w, ∑ i ∈ range (m+1), (H i w - L i w) ≤ total (H m) := by
    induction m with
    | zero =>
      simp only [total]
      exact sum_le_sum fun _ _ => Nat.sub_le _ _
    | succ m ih =>
      simp only [sum_range_succ (n := m+1), sum_add_distrib]
      have eq : total (L (m+1)) + ∑ w, (H (m+1) w - L (m+1) w) = total (H (m+1)) := by
        unfold total
        rw [← sum_add_distrib]
        exact sum_congr rfl fun w _ => Nat.add_sub_of_le (h _ hm w)
      exact (Nat.add_le_add_right ((ih (by omega)).trans (hcross m hm)) _).trans_eq eq
  cases M with
  | zero => simp
  | succ m =>
    refine (sharp m (by omega)).trans ?_
    simpa [total] using (sum_le_sum (s := univ) fun w _ => hcap m (by omega) w)

theorem count_one (L H : ℕ → ℕ) (M k : ℕ) (score place : ℕ → ℕ)
    (h : ∀ i < M, L i ≤ H i)
    (hs : ∀ i < M, L i = H i → 1 ≤ score (place i))
    (hinj : Set.InjOn place ↑(range M))
    (ht : ∀ i < M, place i < k) :
    M ≤ (∑ i ∈ range M, (H i - L i)) + ∑ j ∈ range k, score j := by
  have hb : (range M).image place ⊆ range k := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (ht i (mem_range.mp hi))
  have hp : ∑ i ∈ range M, score (place i) ≤ ∑ j ∈ range k, score j := by
    rw [← sum_image hinj]
    exact sum_le_sum_of_subset hb
  have step (i : ℕ) (hi : i ∈ range M) : 1 ≤ H i - L i + score (place i) := by
    have hh := h i (mem_range.mp hi)
    have h' := hs i (mem_range.mp hi)
    omega
  have eq := sum_le_sum step
  rw [sum_add_distrib] at eq
  simpa using eq.trans (Nat.add_le_add_left hp _)

/-- If usable scales have distinct successful steps, the average
number of successes is at least M-C. For the second block the order
is reindexed separately at each scale. -/
theorem many (A B P Q : ℕ → W → ℕ) (M C k : ℕ) (score place : W → ℕ → ℕ)
    (hA : ∀ i < M, ∀ w, A i w ≤ P i w) (hB : ∀ i < M, ∀ w, B i w ≤ Q i w)
    (hP : ∀ i, i+1 < M → ∀ w, P i w ≤ A (i+1) w)
    (swap : ℕ → W ≃ W) (hQ : ∀ i, i+1 < M → ∀ w, Q i w ≤ B (i+1) (swap i w))
    (cap : ∀ i < M, ∀ w, P i w + Q i w ≤ C)
    (win : ∀ w i, i < M → A i w = P i w → B i w = Q i w → 1 ≤ score w (place w i))
    (hinj : ∀ w, Set.InjOn (place w) ↑(range M))
    (ht : ∀ w i, i < M → place w i < k) :
    Fintype.card W * M ≤ Fintype.card W * C + ∑ w, ∑ j ∈ range k, score w j := by
  let L := fun i w => A i w + B i w
  let H := fun i w => P i w + Q i w
  have h (i : ℕ) (hi : i < M) (w : W) : L i w ≤ H i w := Nat.add_le_add (hA i hi w) (hB i hi w)
  have hl (i : ℕ) (hi : i+1 < M) : total (H i) ≤ total (L (i+1)) := by
    simp only [total,H,L,sum_add_distrib]
    exact Nat.add_le_add (sum_le_sum fun w _ => hP i hi w) (cross _ _ (swap i) (hQ i hi))
  have hm := telescope L H M C h hl cap
  have hw (w : W) (i : ℕ) (hi : i < M) (e : L i w = H i w) : 1 ≤ score w (place w i) := by
    have a := hA i hi w
    have b := hB i hi w
    simp only [L,H] at e
    exact win w i hi (by omega) (by omega)
  have he := sum_le_sum (s := univ) fun w _ => count_one (fun i => L i w) (fun i => H i w)
    M k (score w) (place w) (fun i hi => h i hi w) (hw w) (hinj w) (ht w)
  rw [sum_add_distrib] at he
  simpa using he.trans (Nat.add_le_add_right hm _)

end MRChecks.Scales
#print axioms MRChecks.Scales.many
