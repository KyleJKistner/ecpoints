import Bridge.PowerReplacementSparseIdeals
import Bridge.CurveDiscriminant

/-!
# Comparing prime ideals and completely split rational primes

At an unramified split prime all [K:ℚ] ideals occur. Any remaining prime
ideal of norm at most t lies over a ramified prime or one at most √t.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 130000
namespace ECPoints.Exclusion.Sparse
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical Topology
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open IntermediateField
open OAI.NumberTheory.Transcendence.Arith
open IsDedekindDomain
variable (K : IntermediateField ℚ QB) [NumberField K]
variable [IsGalois ℚ K] {t : ℝ} (ht : 0 ≤ t)
local notation "I₀" => frobeniusBelow K (fun z => z = 1) t

include ht in
theorem split_ideals {q : Nat.Primes} (hq : q ∈ (I₀)) :
    (aboveBelow K t q).card = finrank ℚ K := by
  obtain ⟨h,hq',he⟩ := (mem_frobeniusBelow _ _ q ht).mp hq
  have hf := (frobenius_degree K q hq').mp he
  have hc := places_degree K q
  rw [unram_iff_padE.mp hq',hf,one_mul,mul_one] at hc
  have eq : aboveBelow K t q = pPlaces K q.val := by
    apply Finset.filter_eq_self.mpr
    intro v hv
    rw [norm_over K q v (Subtype.ext (mem_pPlaces.mp hv)),hf,pow_one]
    exact h
  rw [eq,hc]

include ht in
theorem high_norm {q : Nat.Primes} (hq : q ∈ rationalBelow t) (hu : Unram K q)
    (ns : q ∉ (I₀)) (h : q ∉ rationalBelow (Real.sqrt t)) :
    (aboveBelow K t q).card = 0 := by
  have hn : padF K q ≠ 1 := fun hf => ns ((mem_frobeniusBelow _ _ q ht).mpr
    ⟨(mem_rationalBelow _ ht).mp hq,hu,(frobenius_degree K q hu).mpr hf⟩)
  have two : 2 ≤ padF K q := by
    have : 0 < padF K q := padF_pos
    omega
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨eq,hv'⟩ := (mem_aboveBelow K t q v).mp hv
  rw [norm_over K q v eq] at hv'
  apply h
  apply (mem_rationalBelow q (Real.sqrt_nonneg _)).mpr
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ hv'
  exact_mod_cast Nat.pow_le_pow_right q.property.pos two

include ht in
/-- The remainder records the actual ideals over the other rational primes. -/
theorem ideals_remainder (S : Finset Nat.Primes) :
    ∃ r : ℕ, (primeIdeals K t).card = (I₀).card * finrank ℚ K + r ∧
      r ≤ ((rationalBelow (Real.sqrt t)).card + S.card +
        (Discriminant.outside S K).card) * finrank ℚ K := by
  let A := rationalBelow t \ (I₀)
  let C := rationalBelow (Real.sqrt t) ∪ S ∪ Discriminant.outside S K
  let f (q : Nat.Primes) := (aboveBelow K t q).card
  refine ⟨∑ q ∈ A, f q,?_,?_⟩
  · have hs : (I₀) ⊆ rationalBelow t := Finset.filter_subset _ _
    rw [ideals_count,← Finset.sum_sdiff hs,add_comm]
    congr 1
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hq => split_ideals K ht hq
  · have he : ∑ q ∈ A ∩ C, f q = ∑ q ∈ A, f q := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro q hq hn
      have hc : q ∉ C := fun h => hn (Finset.mem_inter.mpr ⟨hq,h⟩)
      simp only [C,Finset.mem_union,not_or] at hc
      obtain ⟨r,ns⟩ := Finset.mem_sdiff.mp hq
      have hu : Unram K q := by
        by_contra h
        exact hc.2 ((Discriminant.mem_outside S K q).mpr ⟨hc.1.2,h⟩)
      exact high_norm K ht r hu ns hc.1.1
    rw [← he]
    calc
      _ ≤ ∑ _q ∈ A ∩ C, finrank ℚ K := Finset.sum_le_sum fun q _ => above_le K t q
      _ = (A ∩ C).card * finrank ℚ K := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_right).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)))

end ECPoints.Exclusion.Sparse

#print axioms ECPoints.Exclusion.Sparse.split_ideals
#print axioms ECPoints.Exclusion.Sparse.high_norm
#print axioms ECPoints.Exclusion.Sparse.ideals_remainder
