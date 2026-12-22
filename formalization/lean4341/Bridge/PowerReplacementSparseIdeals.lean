import Bridge.ProcyclicPrimeCount
import OAI.NumberTheory.Transcendence.Arith.Place.Below
import OAI.NumberTheory.RankCircuits.Place.Inertia
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Prime ideals ordered by absolute norm

A finite place here is exactly a nonzero prime ideal of the ring of integers.
We count each such ideal once, grouping the ideals by their rational prime.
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

def aboveBelow (t : ℝ) (q : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K q.val).filter fun v => (Ideal.absNorm v.asIdeal : ℝ) ≤ t

def primeIdeals (t : ℝ) : Finset (FinPlace K) :=
  (rationalBelow t).biUnion (aboveBelow K t)

theorem mem_aboveBelow (t : ℝ) (q : Nat.Primes) (v : FinPlace K) :
    v ∈ aboveBelow K t q ↔ v.resPrime = q ∧ (Ideal.absNorm v.asIdeal : ℝ) ≤ t := by
  rw [aboveBelow,Finset.mem_filter,mem_pPlaces]
  exact and_congr Subtype.ext_iff.symm Iff.rfl

theorem mem_primeIdeals (v : FinPlace K) {t : ℝ} (ht : 0 ≤ t) :
    v ∈ primeIdeals K t ↔ (Ideal.absNorm v.asIdeal : ℝ) ≤ t := by
  rw [primeIdeals,Finset.mem_biUnion]
  constructor
  · rintro ⟨q,_,hv⟩
    exact ((mem_aboveBelow K t q v).mp hv).2
  · intro hv
    refine ⟨v.resPrime,(mem_rationalBelow v.resPrime ht).mpr ?_,
      (mem_aboveBelow K t v.resPrime v).mpr ⟨rfl,hv⟩⟩
    refine le_trans ?_ hv
    apply Nat.cast_le.mpr
    rw [v.absNorm_eq]
    exact Nat.le_self_pow v.f_pos.ne' _

theorem ideals_count (t : ℝ) :
    (primeIdeals K t).card = ∑ q ∈ rationalBelow t, (aboveBelow K t q).card := by
  apply Finset.card_biUnion
  intro q _ r _ ne
  exact Finset.disjoint_left.mpr fun v hq hr => ne
    (((mem_aboveBelow K t q v).mp hq).1.symm.trans ((mem_aboveBelow K t r v).mp hr).1)

theorem above_le (t : ℝ) (q : Nat.Primes) :
    (aboveBelow K t q).card ≤ finrank ℚ K := by
  let _ : Fact q.val.Prime := ⟨q.property⟩
  exact (Finset.card_filter_le _ _).trans (card_pPlaces_le K q.val)

theorem over_count (q : Nat.Primes) :
    (pPlaces K q.val).card = ((padBase q).primesOver (𝓞 K)).ncard := by
  let ι : FinPlace K → Ideal (𝓞 K) := fun v => v.asIdeal
  have hi : Function.Injective ι := fun _ _ h => HeightOneSpectrum.ext_iff.mpr h
  have e : (↑((pPlaces K q.val).image ι) : Set (Ideal (𝓞 K))) =
      (padBase q).primesOver (𝓞 K) := by
    ext I
    rw [Finset.mem_coe,Finset.mem_image]
    constructor
    · rintro ⟨v,hv,rfl⟩
      have hv' : v.resPrime = q := Subtype.ext (mem_pPlaces.mp hv)
      exact ⟨v.isPrime,⟨hv' ▸ v.under_int.symm⟩⟩
    · intro h
      let v : FinPlace K := ⟨I,h.1,Ideal.ne_bot_of_mem_primesOver (padBase_ne q) h⟩
      refine ⟨v,mem_pPlaces.mpr ?_,rfl⟩
      let _ := h.2
      change Ideal.absNorm (I.under ℤ) = q.val
      rw [← Ideal.over_def I (padBase q)]
      exact padBase_card q
  rw [← e,Set.ncard_coe_finset,Finset.card_image_of_injective _ hi]

variable [IsGalois ℚ K]

theorem places_degree (q : Nat.Primes) :
    (pPlaces K q.val).card * (padE K q * padF K q) = finrank ℚ K := by
  rw [over_count,← IsGalois.card_aut_eq_finrank]
  exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (padBase q) (𝓞 K) Gal(K/ℚ)

theorem norm_over (q : Nat.Primes) (v : FinPlace K) (hv : v.resPrime = q) :
    Ideal.absNorm v.asIdeal = q.val ^ padF K q := by
  have : v.asIdeal.LiesOver (padBase q) := ⟨hv ▸ v.under_int.symm⟩
  rw [v.absNorm_eq,hv,padF,Ideal.inertiaDegIn_eq_inertiaDeg (padBase q) v.asIdeal Gal(K/ℚ)]
  rfl

theorem frobenius_degree (q : Nat.Primes) (h : Unram K q) :
    atPrime K q = 1 ↔ padF K q = 1 := by
  rw [pad_frob_unique h (atPrime_spec K q),← h.orderOf_frobeniusAt (placement K q)]
  exact orderOf_eq_one_iff.symm

end ECPoints.Exclusion.Sparse

#print axioms ECPoints.Exclusion.Sparse.mem_primeIdeals
#print axioms ECPoints.Exclusion.Sparse.ideals_count
#print axioms ECPoints.Exclusion.Sparse.above_le
#print axioms ECPoints.Exclusion.Sparse.over_count
#print axioms ECPoints.Exclusion.Sparse.places_degree
#print axioms ECPoints.Exclusion.Sparse.norm_over
#print axioms ECPoints.Exclusion.Sparse.frobenius_degree
