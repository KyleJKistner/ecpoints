import Bridge.ConductorMarking

/-!
# Finite conductor tuples

The conductor outside S is squarefree. Its prime factors independently
carry nonidentity tame inertia labels. The family over the conductor
cutoff has cardinality D_sum, including the empty tuple at conductor 1.
Excluding a specified cyclic subgroup at a finite set of primes gives
A_sum. The types are finite even for negative real cutoffs.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open Filter Topology
open scoped Classical

variable {G : Type}

def conductors (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter Squarefree

def prime {m : ℕ} (q : ↥m.primeFactors) : Nat.Primes :=
  ⟨q.val, Nat.prime_of_mem_primeFactors q.property⟩

abbrev Pack (L : Nat.Primes → Finset G) (X : ℝ) :=
  Σ m : ↥(conductors X), ∀ q : ↥m.val.primeFactors, ↥(L (prime q))

theorem pack_card (L : Nat.Primes → Finset G) (X : ℝ) :
    (Fintype.card (Pack L X) : ℝ) =
    ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, sqfreeMult (fun q => ((L q).card : ℝ)) m := by
  let w (m : ℕ) := ∏ q : ↥m.primeFactors, ((L (prime q)).card : ℝ)
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp only [Fintype.card_pi, Fintype.card_coe, Nat.cast_prod]
  change (∑ m : ↥(conductors X), w m.val) = _
  rw [Finset.sum_coe_sort, conductors, Finset.sum_filter]
  rfl

variable (G) [CommGroup G] [Fintype G]

def labels (S : PrimeSet) (q : Nat.Primes) : Finset G :=
  if q ∈ S then ∅ else tameInertiaElems G q

def avoid (S T : PrimeSet) (g : G) (q : Nat.Primes) : Finset G :=
  if q ∈ T then tameInertiaElemsAvoid G g q else labels G S q

abbrev Sample (S : PrimeSet) (X : ℝ) := Pack (labels G S) X

theorem labels_card (S : PrimeSet) (q : Nat.Primes) :
    (labels G S q).card = localWeight G S q := by
  by_cases h : q ∈ S
  · simp [labels,h,localWeight_mem G S h]
  · simpa only [labels,h,↓reduceIte] using card_tameInertiaElems_eq_localWeight G S h

theorem sample_card (S : PrimeSet) (X : ℝ) :
    (Fintype.card (Sample G S X) : ℝ) = D_sum G S X := by
  rw [pack_card]
  simp only [labels_card, D_sum]

theorem avoid_card (S T : PrimeSet) {g : G} (hg : g ≠ 1)
    (hT : ∀ q ∈ T, q ∉ sieveExclude G S ∧ (q.val : ZMod (Monoid.exponent G)) = 1)
    (X : ℝ) :
    (Fintype.card (Pack (avoid G S T g) X) : ℝ) =
      A_sum G S (Nat.totient (orderOf g) : ℝ) T X := by
  have hw : (fun q => ((avoid G S T g q).card : ℝ)) =
      sievePrimeWeight G S (Nat.totient (orderOf g) : ℝ) T := by
    funext q
    by_cases hq : q ∈ T
    · obtain ⟨he, hm⟩ := hT q hq
      have ho : q ∉ S := fun h => he (Finset.mem_union_left _ h)
      have hd : Monoid.exponent G ∣ q.val - 1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_sub q.property.one_lt.le, hm, Nat.cast_one, sub_self]
      have hdiv := (orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one g)).trans hd
      simpa only [avoid,sievePrimeWeight,hq,↓reduceIte] using
        card_tameInertiaElemsAvoid_eq_sub G S ho hg hdiv
    · simp only [avoid,sievePrimeWeight,hq,↓reduceIte,labels_card]
  rw [pack_card,hw]
  rfl

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.sample_card
#print axioms ECPoints.Conductor.HaarFinite.Tame.avoid_card
