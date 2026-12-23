import MRField.HighDigits

/-!
# Counting distinct drops above any depth

Only the size of the first digits that survive through that depth
matters. The same initial interval can be discarded on both sides.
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

def after (s : Finset ℕ) (l : ℕ) := s.filter (l < ·)

theorem long_bound {p r : ℕ} (hp : p.Prime) (hsize : Nat.card (digits E l) ∣ p^r) :
    (after (lengths E) l).card ≤ r := by
  let B := (range r).image (fun n => p^n)
  let A := (few E).toFinset.filter (l ≤ ·)
  have maps : Set.MapsTo (fun i => Nat.card (digits E (i+1))) (A : Set ℕ) (B : Set ℕ) := by
    intro i hi
    obtain ⟨hi,hli⟩ := mem_filter.mp hi
    have rel := (AddSubgroup.card_dvd_of_le (decreasing E (Nat.le_succ_of_le hli))).trans hsize
    obtain ⟨k,hk,eq⟩ := (Nat.dvd_prime_pow hp).mp rel
    have bound := (changed E i ((few E).mem_toFinset.mp hi)).trans_le
      ((AddSubgroup.card_le_of_le (decreasing E hli)).trans
        (Nat.le_of_dvd (pow_pos hp.pos _) hsize))
    have hlt : k < r := lt_of_le_of_ne hk (by intro h; rw [h] at eq; exact bound.ne eq)
    exact mem_image.mpr ⟨k,mem_range.mpr hlt,eq.symm⟩
  have sub : (A : Set ℕ) ⊆ changes E := fun _ h =>
    (few E).mem_toFinset.mp (mem_filter.mp h).1
  have b := Set.ncard_le_ncard_of_injOn _ maps ((inj E).mono sub) (B.finite_toSet)
  rw [Set.ncard_coe_finset,Set.ncard_coe_finset] at b
  have bound : A.card ≤ r := b.trans (card_image_le.trans (card_range _).le)
  have incl : after (lengths E) l ⊆ A.image (·+1) := by
    intro n hn
    obtain ⟨hi,h⟩ := mem_filter.mp hn
    obtain ⟨i,he,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨he,by omega⟩,rfl⟩
  exact (card_le_card incl).trans (card_image_le.trans bound)

theorem before_after (s : Finset ℕ) (l : ℕ) (hs : 0 ∉ s) : s.card ≤ l + (after s l).card := by
  have incl : s ⊆ (range l).image (·+1) ∪ after s l := by
    intro n hn
    by_cases h : l < n
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
    have hn' : n ≠ 0 := fun h => hs (h ▸ hn)
    exact mem_union_left _ (mem_image.mpr ⟨n-1,mem_range.mpr (by omega),by omega⟩)
  exact (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (card_range _).le) le_rfl))

theorem no_zero (E : AddMonoid.End U) [Finite E.ker] : 0 ∉ lengths E := by
  simp [lengths]

omit [Finite D.ker] in
theorem sharp (c : Compare D E l) {p r : ℕ} (hp : p.Prime) (hs : Nat.card D.ker ∣ p^r) :
    (lengths E).card ≤ l + r :=
  (before_after _ l (no_zero E)).trans
    (Nat.add_le_add le_rfl (long_bound hp ((high_dvd c).trans hs)))

end MRField.LiftGap
#print axioms MRField.LiftGap.long_bound
#print axioms MRField.LiftGap.sharp
