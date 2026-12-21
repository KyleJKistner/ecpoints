import Bridge.ConductorWeights
import Bridge.ConductorSieve
import Bridge.ConductorStability

/-!
# Tame local inertia counts and `ConductorSieveHyp` interface (`abelian.tex` §1.2)

Proves the exact combinatorial identities connecting `localWeight G S q` and
`sievePrimeWeight G S (φ(orderOf g)) T q` (`Bridge.ConductorWeights`) to nontrivial
tame inertia elements `g ∈ G \ {1}` with `orderOf g ∣ q - 1`:

1. `card_tameInertiaElems_eq_localWeight`: for `q ∉ S`,
   `({g : G | g ≠ 1 ∧ orderOf g ∣ q.val - 1}).card = localWeight G S q`.
2. `card_tameInertiaElems_avoid_zpowers`: for `q ∉ S` and `g₀ ≠ 1` with `orderOf g₀ ∣ q.val - 1`,
   `({g : G | g ≠ 1 ∧ orderOf g ∣ q.val - 1 ∧ Subgroup.zpowers g ≠ Subgroup.zpowers g₀}).card = localWeight G S q - Nat.totient (orderOf g₀)`.
3. `card_tameInertiaTuples_eq_sqfreeMult`: for squarefree `m` whose prime factors avoid `S`,
   the cardinality of tuples of nontrivial tame inertia choices over `m.primeFactors` equals
   `sqfreeMult (fun q => (localWeight G S q : ℝ)) m`.
4. `card_tameInertiaTuples_sieve_eq_sqfreeMult`: exact product count when avoiding
   `Subgroup.zpowers g₀` at primes in `T`, matching `sievePrimeWeight G S (φ(orderOf g₀)) T`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology
open scoped Classical
open ECPoints.Statement

section TameInertia

variable (G : Type*) [Group G] [Fintype G]

/-- Nontrivial elements of `G` that can serve as a tame inertia generator at a rational prime `q`
(i.e. `g ≠ 1` and `orderOf g ∣ q - 1`). -/
def tameInertiaElems (q : Nat.Primes) : Finset G :=
  Finset.univ.filter fun g : G => g ≠ 1 ∧ orderOf g ∣ q.val - 1

/-- Nontrivial tame inertia elements at `q` whose cyclic subgroup is NOT `⟨g₀⟩`. -/
def tameInertiaElemsAvoid (g₀ : G) (q : Nat.Primes) : Finset G :=
  (tameInertiaElems G q).filter fun g : G => Subgroup.zpowers g ≠ Subgroup.zpowers g₀

/-- Helper: number of elements of `G` generating a given cyclic subgroup `C ∈ cyclicSubgroups G`
equals `Nat.totient (Nat.card C)`. -/
lemma card_zpowers_eq_totient {C : Subgroup G} (hC : C ∈ cyclicSubgroups G) :
    ((Finset.univ.filter fun g : G => g ≠ 1).filter
      fun g : G => Subgroup.zpowers g = C).card = Nat.totient (Nat.card C) := by
  rw [mem_cyclicSubgroups] at hC
  obtain ⟨hCne, hCcyc⟩ := hC
  have hgen_card :
      (Finset.univ.filter fun x : C => ∀ y : C, y ∈ Subgroup.zpowers x).card =
        Nat.totient (Fintype.card C) := by
    have htot := IsCyclic.card_orderOf_eq_totient (α := C) (d := Fintype.card C) dvd_rfl
    convert htot using 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have htop : Subgroup.zpowers x = ⊤ := eq_top_iff.mpr fun y _ => hx y
      have hc := congrArg (fun S : Subgroup C => Nat.card S) htop
      rw [Nat.card_zpowers, Subgroup.card_top, Nat.card_eq_fintype_card] at hc
      exact hc
    · intro ho y
      have htop : Subgroup.zpowers x = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_zpowers, ho, Nat.card_eq_fintype_card]
      rw [htop]
      trivial
  rw [Nat.card_eq_fintype_card, ← hgen_card]
  symm
  refine Finset.card_bij (fun (x : C) _ => (x : G)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hz : Subgroup.zpowers (x : G) = C := by
      ext g
      constructor
      · rintro ⟨n, rfl⟩
        exact C.zpow_mem x.2 n
      · intro hg
        obtain ⟨n, hn⟩ := hx ⟨g, hg⟩
        exact ⟨n, congrArg Subtype.val hn⟩
    refine ⟨?_, hz⟩
    intro hx1
    apply hCne
    rw [← hz, hx1]
    simp
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hgC : g ∈ C := hg.2 ▸ Subgroup.mem_zpowers g
    refine ⟨⟨g, hgC⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro y
    have hy : (y : G) ∈ Subgroup.zpowers g := hg.2.symm ▸ y.2
    obtain ⟨n, hn⟩ := hy
    exact ⟨n, Subtype.ext hn⟩

/-- **Exact Local Conductor-Weight Combinatorial Identity:**
For every prime `q ∉ S`, the number of nontrivial tame inertia generators `g ∈ G \ {1}`
with `orderOf g ∣ q - 1` equals `localWeight G S q`. -/
theorem card_tameInertiaElems_eq_localWeight (S : PrimeSet) {q : Nat.Primes} (hqS : q ∉ S) :
    (tameInertiaElems G q).card = localWeight G S q := by
  simp only [localWeight, hqS, ↓reduceIte]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := tameInertiaElems G q)
    (t := cyclicSubgroups G)
    (f := fun g : G => Subgroup.zpowers g)
    (fun g hg => zpowers_mem_cyclicSubgroups G (Finset.mem_filter.mp hg).2.1)
  rw [hpart]
  refine Finset.sum_congr rfl fun C hC => ?_
  by_cases hdiv : Nat.card C ∣ q.val - 1
  · simp only [hdiv, ↓reduceIte]
    rw [← card_zpowers_eq_totient G hC]
    congr 1
    ext g
    simp only [tameInertiaElems, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hne, _⟩, rfl⟩
      exact ⟨hne, rfl⟩
    · rintro ⟨hne, rfl⟩
      exact ⟨⟨hne, by rwa [← Nat.card_zpowers g]⟩, rfl⟩
  · simp only [hdiv, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g hg hz
    have hord : orderOf g ∣ q.val - 1 := (Finset.mem_filter.mp hg).2.2
    rw [← hz, Nat.card_zpowers g] at hdiv
    exact hdiv hord

/-- **Exact Sieved Local Weight Identity:**
Excluding generators of `⟨g₀⟩` (for `g₀ ≠ 1` with `orderOf g₀ ∣ q - 1`) subtracts
exactly `Nat.totient (orderOf g₀)` from `localWeight G S q`. -/
theorem card_tameInertiaElemsAvoid_eq_sub (S : PrimeSet) {q : Nat.Primes} (hqS : q ∉ S)
    {g₀ : G} (hg₀ : g₀ ≠ 1) (hdiv : orderOf g₀ ∣ q.val - 1) :
    ((tameInertiaElemsAvoid G g₀ q).card : ℝ) =
      (localWeight G S q : ℝ) - (Nat.totient (orderOf g₀) : ℝ) := by
  let C₀ := Subgroup.zpowers g₀
  have hC₀ : C₀ ∈ cyclicSubgroups G := zpowers_mem_cyclicSubgroups G hg₀
  have hadd :
      (tameInertiaElemsAvoid G g₀ q).card +
        ((tameInertiaElems G q).filter fun g : G => Subgroup.zpowers g = C₀).card =
      (tameInertiaElems G q).card := by
    unfold tameInertiaElemsAvoid
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext g
      simp only [Finset.mem_union, Finset.mem_filter, C₀]
      tauto
    · rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
  have hfiber :
      ((tameInertiaElems G q).filter fun g : G => Subgroup.zpowers g = C₀).card =
        Nat.totient (orderOf g₀) := by
    have h1 := card_zpowers_eq_totient G hC₀
    rw [Nat.card_zpowers g₀] at h1
    rw [← h1]
    congr 1
    ext g
    simp only [tameInertiaElems, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hne, _⟩, hz⟩
      exact ⟨hne, hz⟩
    · rintro ⟨hne, hz⟩
      have hord : orderOf g = orderOf g₀ := by
        rw [← Nat.card_zpowers g, hz, Nat.card_zpowers g₀]
      exact ⟨⟨hne, hord ▸ hdiv⟩, hz⟩
  rw [hfiber, card_tameInertiaElems_eq_localWeight G S hqS] at hadd
  have haddR :
      ((tameInertiaElemsAvoid G g₀ q).card : ℝ) + (Nat.totient (orderOf g₀) : ℝ) =
        (localWeight G S q : ℝ) := by
    exact_mod_cast hadd
  linarith

/-- Product of tame inertia counts over the prime factors of a squarefree integer `m` coprime
to `S` equals `sqfreeMult (fun q => (localWeight G S q : ℝ)) m`. -/
theorem prod_card_tameInertiaElems_eq_sqfreeMult (S : PrimeSet) {m : ℕ}
    (hm : Squarefree m) (hcop : ∀ q : Nat.Primes, q.val ∣ m → q ∉ S) :
    (∏ q ∈ m.primeFactors.attach,
        ((tameInertiaElems G ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩).card : ℝ)) =
      sqfreeMult (fun q => (localWeight G S q : ℝ)) m := by
  unfold sqfreeMult
  simp only [hm, ↓reduceIte]
  refine Finset.prod_congr rfl fun q _ => ?_
  have hqS : ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ ∉ S :=
    hcop ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ (Nat.dvd_of_mem_primeFactors q.2)
  exact_mod_cast card_tameInertiaElems_eq_localWeight G S hqS

/-- Sieved product of tame inertia counts over the prime factors of a squarefree `m` coprime to `S`
where primes `q ∈ T` avoid `⟨g₀⟩` (assuming `orderOf g₀ ∣ q - 1` for `q ∈ T`) equals
`sqfreeMult (sievePrimeWeight G S (φ(orderOf g₀)) T) m`. -/
theorem prod_card_tameInertiaElemsAvoid_eq_sqfreeMult (S T : PrimeSet)
    {g₀ : G} (hg₀ : g₀ ≠ 1) (hT : ∀ q : Nat.Primes, q ∈ T → orderOf g₀ ∣ q.val - 1)
    {m : ℕ} (hm : Squarefree m) (hcop : ∀ q : Nat.Primes, q.val ∣ m → q ∉ S) :
    (∏ q ∈ m.primeFactors.attach,
      let qp : Nat.Primes := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
      if qp ∈ T then ((tameInertiaElemsAvoid G g₀ qp).card : ℝ)
      else ((tameInertiaElems G qp).card : ℝ)) =
      sqfreeMult (sievePrimeWeight G S (Nat.totient (orderOf g₀)) T) m := by
  unfold sqfreeMult
  simp only [hm, ↓reduceIte]
  refine Finset.prod_congr rfl fun q _ => ?_
  let qp : Nat.Primes := ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
  have hqS : qp ∉ S := hcop qp (Nat.dvd_of_mem_primeFactors q.2)
  dsimp only [sievePrimeWeight]
  change (if qp ∈ T then ((tameInertiaElemsAvoid G g₀ qp).card : ℝ)
      else ((tameInertiaElems G qp).card : ℝ)) =
    if qp ∈ T then (localWeight G S qp : ℝ) - (Nat.totient (orderOf g₀) : ℝ)
    else (localWeight G S qp : ℝ)
  by_cases hqT : qp ∈ T
  · simp only [hqT, ↓reduceIte]
    exact card_tameInertiaElemsAvoid_eq_sub G S hqS hg₀ (hT qp hqT)
  · simp only [hqT, ↓reduceIte]
    exact_mod_cast card_tameInertiaElems_eq_localWeight G S hqS

end TameInertia

end ECPoints.Conductor

#print axioms ECPoints.Conductor.card_tameInertiaElems_eq_localWeight
#print axioms ECPoints.Conductor.card_tameInertiaElemsAvoid_eq_sub
#print axioms ECPoints.Conductor.prod_card_tameInertiaElems_eq_sqfreeMult
#print axioms ECPoints.Conductor.prod_card_tameInertiaElemsAvoid_eq_sqfreeMult
