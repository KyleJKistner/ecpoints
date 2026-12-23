import MRField.HistoryLaw

/-!
# A bound for the old primes in the interval being resampled

An anchor in the very direction of the fresh prime need not lie
outside its interval. The smaller history field can be ramified at
that anchor even though every fresh trial must use a single common
pool. We estimate the error from restoring all such primes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace MRField.Frobenius
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Prime.PIT Local IntermediateField Finset
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : Nat.Primes} {G : Type} [Group G]
open Real NumberField OAI.NumberTheory.RankCircuits.PNT ZetaPrime
open CyclicTests
variable [Fintype G] {R R' : Finset Nat.Primes} {N : ℕ} [NeZero N] {Y t u : ℝ}


theorem row_cap (q : GK L →* G) (f : G → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (p : Nat.Primes) : row q N f p ≤ scale L * Fintype.card G := by
  unfold row
  split
  · have h (y : G) : randomize N f y ≤ 1 :=
      (le_abs_self _).trans (randomize_abs N f
        (fun z => by rw [abs_of_nonneg (hf z).1]; exact (hf z).2) y)
    refine le_trans (sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => h _))) ?_
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (card_ones p L) (Nat.cast_nonneg _)
  · exact mul_nonneg (scale_pos L).le (Nat.cast_nonneg _)

theorem restore (q : GK L →* G) (f : G → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (hs : R ⊆ R') :
    0 ≤ observations q N f R u t - observations q N f R' u t ∧
    observations q N f R u t - observations q N f R' u t ≤
      R'.card * (scale L * Fintype.card G) := by
  have hsub : segment R' u t ⊆ segment R u t := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_segment.mp hp
    exact mem_segment.mpr ⟨h₁,h₂,mt (@hs p) h₃⟩
  have hd : segment R u t \ segment R' u t ⊆ R' := by
    intro p hp
    obtain ⟨hm,hout⟩ := mem_sdiff.mp hp
    exact Classical.byContradiction fun hn =>
      hout (mem_segment.mpr ⟨(mem_segment.mp hm).1,(mem_segment.mp hm).2.1,hn⟩)
  rw [observations,observations,← sum_sdiff_eq_sub hsub]
  refine ⟨sum_nonneg fun p _ => row_nonneg _ _ _ (fun x => (hf x).1) _,?_⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hd
    (fun _ _ _ => row_nonneg _ _ _ (fun x => (hf x).1) _))
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := R') fun p _ => row_cap (N := N) q f hf p)

end MRField.Frobenius
#print axioms MRField.Frobenius.restore
