import Bridge.PowerReplacementRationalPlaces

/-!
# Removing ramified primes and primes of higher degree

K need not be Galois. Ramification is excluded using a single larger
field M, so that all subfield tests use the identical Frobenius sample.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open OAI.NumberTheory.Transcendence.Arith
open IntermediateField
open ECPoints.Exclusion.Sparse

variable (M K : IntermediateField ℚ QB) [NumberField M] [NumberField K]

def unramBelow (t : ℝ) : Finset Nat.Primes := (rationalBelow t).filter (Unram M)

theorem under_unram (h : K ≤ M) {q : Nat.Primes} (hu : Unram M q) : Unram K q := by
  let _ := (IntermediateField.inclusion h).toAlgebra
  exact fun hd => hu (dvd_trans hd (discr_dvd_discr K M))

variable {t : ℝ} (ht : 0 ≤ t)
include ht

theorem one_subset {q : Nat.Primes} (hq : q ∈ rationalBelow t) (hu : Unram K q) :
    degreeOne K q ⊆ aboveBelow K t q := by
  intro v hv
  obtain ⟨hqv,hdeg⟩ := (mem_degreeOne K q v).mp hv
  rw [FinPlace.deg,unram_e K q hu v hqv,one_mul] at hdeg
  rw [mem_aboveBelow,v.absNorm_eq,hqv,hdeg,pow_one]
  exact ⟨rfl,(mem_rationalBelow _ ht).mp hq⟩

theorem one_eq {q : Nat.Primes} (hq : q ∈ rationalBelow t) (hu : Unram K q)
    (h : q ∉ rationalBelow (Real.sqrt t)) : degreeOne K q = aboveBelow K t q := by
  refine Finset.Subset.antisymm (one_subset K ht hq hu) ?_
  intro v hv
  obtain ⟨hqv,hv'⟩ := (mem_aboveBelow K t q v).mp hv
  rw [mem_degreeOne,FinPlace.deg,unram_e K q hu v hqv,one_mul]
  refine ⟨hqv,?_⟩
  by_contra hn
  have two : 2 ≤ v.f := by
    have := v.f_pos
    omega
  apply h
  rw [v.absNorm_eq,hqv] at hv'
  apply (mem_rationalBelow q (Real.sqrt_nonneg _)).mpr
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ hv'
  exact_mod_cast Nat.pow_le_pow_right q.property.pos two

theorem ideals_remainder (le : K ≤ M) (S : Finset Nat.Primes) :
    ∃ r : ℕ, (primeIdeals K t).card =
      (∑ q ∈ unramBelow M t, (degreeOne K q).card) + r ∧
      r ≤ ((rationalBelow (Real.sqrt t)).card + S.card +
        (Discriminant.outside S M).card) * finrank ℚ K := by
  let A := rationalBelow t
  let C := rationalBelow (Real.sqrt t) ∪ S ∪ Discriminant.outside S M
  let d (q : Nat.Primes) := if Unram M q then (degreeOne K q).card else 0
  let f (q : Nat.Primes) := (aboveBelow K t q).card - d q
  refine ⟨∑ q ∈ A, f q,?_,?_⟩
  · rw [Sparse.ideals_count,unramBelow,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    symm
    apply Nat.add_sub_of_le
    split
    · exact Finset.card_le_card (one_subset K ht hq (under_unram M K le ‹_›))
    · exact Nat.zero_le _
  · have he : ∑ q ∈ A ∩ C, f q = ∑ q ∈ A, f q := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro q hq hn
      have hc : q ∉ C := fun h => hn (Finset.mem_inter.mpr ⟨hq,h⟩)
      simp only [C,Finset.mem_union,not_or] at hc
      have hu : Unram M q := by
        by_contra h
        exact hc.2 ((Discriminant.mem_outside S M q).mpr ⟨hc.1.2,h⟩)
      simp only [f,d,ite_eq_left hu,one_eq K ht hq (under_unram M K le hu) hc.1.1,Nat.sub_self]
    rw [← he]
    calc
      _ ≤ ∑ _q ∈ A ∩ C, finrank ℚ K :=
        Finset.sum_le_sum fun q _ => (Nat.sub_le _ _).trans (above_le K t q)
      _ = (A ∩ C).card * finrank ℚ K := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_right).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)))

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.under_unram
#print axioms ECPoints.Exclusion.PrimeIdeals.one_subset
#print axioms ECPoints.Exclusion.PrimeIdeals.one_eq
#print axioms ECPoints.Exclusion.PrimeIdeals.ideals_remainder
