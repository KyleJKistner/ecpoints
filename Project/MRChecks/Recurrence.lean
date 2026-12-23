import MRChecks.Support

/-!
# Positive boxes from invariance of the finite-dimensional laws

An exchangeable array permits arbitrarily many copies of a single slice in one
new direction. Measurability is only required after completing the measure.
The slices can be strongly correlated. Two copies suffice at each step.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Recurrence
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal

variable {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The event of observing a pair of slices has positive probability.
The hypotheses refer only to equal one-slice and equal two-slice laws. -/
theorem pair {S T : Set Ω} (U : ℕ → Set Ω)
    (hm : ∀ i, NullMeasurableSet (U i) μ)
    (one : ∀ i, μ (U i) = μ S) (two : ∀ i j, i ≠ j → μ (U i ∩ U j) = μ T)
    (pos : 0 < μ S) : 0 < μ T := by
  by_contra! h
  have ht := nonpos_iff_eq_zero.mp h
  have hs := ENNReal.toReal_pos (ne_of_gt pos) (measure_ne_top μ S)
  change 0 < μ.real S at hs
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / μ.real S)
  have hd : Set.Pairwise (↑(Finset.range n)) (fun i j => AEDisjoint μ (U i) (U j)) := by
    intro i _ j _ hne
    exact (two i j hne).trans ht
  have hsum := measureReal_biUnion_finset₀ (μ := μ) (f := U) hd (fun i _ => hm i)
  have hp : μ.real (⋃ i ∈ Finset.range n, U i) ≤ 1 := measureReal_le_one
  rw [hsum] at hp
  have hr (i : ℕ) : μ.real (U i) = μ.real S := by simp only [measureReal_def,one]
  simp only [hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hp
  exact (not_lt.mpr hp) ((div_lt_iff₀ hs).mp hn)

/-- One step adjoins a second slice, with all previously doubled directions
shared between the two slices. -/
def repeatable (S T : Set Ω) : Prop :=
  ∃ U : ℕ → Set Ω, (∀ i, NullMeasurableSet (U i) μ) ∧
    (∀ i, μ (U i) = μ S) ∧ ∀ i j, i ≠ j → μ (U i ∩ U j) = μ T

/-- An arbitrary finite sequence of doublings, followed by an inclusion.
One can use the same ambient probability space for all the arrays. -/
def box (S C : Set Ω) : Prop :=
  ∃ (d : ℕ) (T : ℕ → Set Ω), T 0 = S ∧ (∀ j < d, repeatable μ (T j) (T (j+1))) ∧
    T d ≤ᵐ[μ] C

theorem preserve {S C : Set Ω} (b : box μ S C) (h : 0 < μ S) : 0 < μ C := by
  obtain ⟨d,T,hT,ht,hi⟩ := b
  have hp (j : ℕ) (hj : j ≤ d) : 0 < μ (T j) := by
    induction j with
    | zero => exact hT.symm ▸ h
    | succ j ih =>
      obtain ⟨U,hm,h1,h2⟩ := ht j hj
      exact pair μ U hm h1 h2 (ih (Nat.le_of_succ_le hj))
  exact lt_of_lt_of_le (hp d le_rfl) (measure_mono_ae hi)

/-- If failure can be doubled into a box of selected vertices, then
success on compatible other corners implies success on the selection. -/
theorem promote {E C W : Set Ω}
    (boxes : box μ (E \ W) (C \ W)) (h : C ≤ᵐ[μ] W) : E ≤ᵐ[μ] W := by
  rw [ae_le_set]
  by_contra h'
  exact (ne_of_gt (preserve μ boxes (pos_iff_ne_zero.mpr h'))) (ae_le_set.mp h)

end MRChecks.Recurrence
#print axioms MRChecks.Recurrence.promote
