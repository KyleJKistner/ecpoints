import MRField.FieldLadder

/-!
# Stability of the set of finite lengths under a bounded lattice change

A drop above the comparison loss forces a drop within the loss on
the other side. This remains true if the residual dimensions on the
working side are unbounded, even if many factors have small length.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace MRField.LiftGap
open Finset MRChecks.Windows
open scoped Classical
variable {M U : Type} [AddCommGroup M] [AddCommGroup U]
  {D : AddMonoid.End M} {E : AddMonoid.End U} {l : ℕ}
  [Finite D.ker] [Finite E.ker]

theorem nearby (c : Compare D E l) {n : ℕ} (hn : n ∈ lengths E) (hl : l < n) :
    ∃ j ∈ lengths D, n ≤ j+l ∧ j ≤ n+l := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  have drop : digits E (i+1) < digits E i := (few E).mem_toFinset.mp hi
  by_contra! h
  have gap : free (lengths D) (i-l) (i+1+l+1) := by
    intro j hj
    have := h j hj
    omega
  apply drop.not_ge
  intro x hx
  rw [mem] at hx ⊢
  obtain ⟨ker,y,hy⟩ := hx
  have kill : (E ^ (i+1)) y = 0 := by rw [pow_succ',end_mul,hy,ker]
  obtain ⟨z,_,hz⟩ := across D gap c (n := i+1) (by omega) (by omega) y kill
  rw [show i+1+l+1-(i+1)+(i-l) = i+1 by omega,show i-l+l = i by omega,hy] at hz
  exact ⟨ker,z,hz⟩

def spread (l : ℕ) (s : Finset ℕ) :=
  (range l).image (·+1) ∪ (s ×ˢ range (2*l+1)).image (fun w => w.1 + w.2 - l)

theorem spread_bound (l : ℕ) (s : Finset ℕ) :
    (spread l s).card ≤ l + s.card * (2*l+1) := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [card_range,card_product,card_range]

theorem covered (c : Compare D E l) : lengths E ⊆ spread l (lengths D) := by
  intro n hn
  by_cases h : l < n
  · obtain ⟨j,hj,lo,hi⟩ := nearby c hn h
    exact mem_union_right _ (mem_image.mpr ⟨(j,n+l-j),
      mem_product.mpr ⟨hj,mem_range.mpr (by omega)⟩,show j+(n+l-j)-l=n by omega⟩)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  exact mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)

theorem few_transferred (c : Compare D E l) :
    (lengths E).card ≤ l + (lengths D).card * (2*l+1) :=
  (card_le_card (covered c)).trans (spread_bound _ _)

theorem from_residual (c : Compare D E l) {p r : ℕ} (hp : p.Prime)
    (hsize : Nat.card D.ker ∣ p^r) :
    (lengths E).card ≤ l + r * (2*l+1) :=
  (few_transferred c).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (MRScout.FieldLadder.rank_bound D hp hsize)) _)

end MRField.LiftGap
#print axioms MRField.LiftGap.nearby
#print axioms MRField.LiftGap.from_residual
