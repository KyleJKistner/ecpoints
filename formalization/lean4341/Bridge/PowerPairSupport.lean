import Bridge.PowerPairPrefix
import Bridge.CommonHistorySupport

/-!
# A divisor known before the next right-hand draw

Take the distinct prime divisors of the baseline and the right primes
already seen. No later right draw enters this integer. Duplicate primes
cost nothing for this exclusion, although collisions may fail other tests.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open Selmer.Support
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  {X : ℝ}

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal

variable {k : ℕ}

include hp hG in
theorem divides (a : ↥(MarkedSpace G X))
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (v : Nat.Primes)
    (hv : IsRamifiedAt v (ℓ.comp a.val.val)) : v.val ∣ kwConductor (fixedField a.val) := by
  obtain ⟨m,hm,hk⟩ := Patching.marked_kw p hp hG a.val
  have h : Admits a.val.val (kwConductor (fixedField a.val)) :=
    (admits_iff_field (marked_lc a.val)).mpr
      (Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ fixedField a.val ≤ cyclotomicSubfield d})
        ⟨m,hm,hk⟩)
  obtain ⟨g,hg,ne⟩ := hv
  by_contra hn
  have hk' := h.2
  rw [← ker_cyclModMap_eq_fixingSubgroup h.1] at hk'
  have hmiss : v.val ∉ (kwConductor (fixedField a.val)).primeFactors :=
    fun h' => hn (Nat.dvd_of_mem_primeFactors h')
  have hi := MonoidHom.mem_ker.mp (hk' (MonoidHom.mem_ker.mpr
    (cyclModMap_loc_inertia_eq_one_of_not_mem _ hmiss hg)))
  exact ne ((congrArg ℓ hi).trans (map_one ℓ))

def support (a : ↥(MarkedSpace G X)) (R : Finset Nat.Primes) : Finset ℕ :=
  (kwConductor (fixedField a.val)).primeFactors ∪ R.image Subtype.val

def charge (a : ↥(MarkedSpace G X)) (R : Finset Nat.Primes) : ℕ :=
  ∏ n ∈ support a R, n

theorem charge_dvd (a b : ↥(MarkedSpace G X)) (R : Finset Nat.Primes)
    (hR : ∀ v ∈ R, v.val ∣ kwConductor (fixedField b.val)) :
    charge a R ∣ product a b := by
  apply Finset.prod_primes_dvd
  · intro n hn
    rcases Finset.mem_union.mp hn with h | h
    · exact Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors h)
    · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
      exact Nat.prime_iff.mp q.property
  · intro n hn
    rcases Finset.mem_union.mp hn with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors h) _
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact dvd_mul_of_dvd_right (hR q hq) _

include hp hG in
theorem covers (a : ↥(MarkedSpace G X)) (R : Finset Nat.Primes) (v : Nat.Primes)
    (h : v.val ∣ kwConductor (fixedField a.val) ∨ v ∈ R) :
    v.val ∣ charge a R := by
  apply Finset.dvd_prod_of_mem (fun n => n)
  refine Finset.mem_union.mpr (h.imp ?_ (Finset.mem_image_of_mem Subtype.val))
  exact fun h' => Nat.mem_primeFactors.mpr ⟨v.property,h',(positive p hp hG a).ne'⟩

include hp hG in
theorem earlier (a : ↥(MarkedSpace G X))
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S R U : Finset Nat.Primes) (hb : ∀ v, IsBadPrime E p v → v ∈ S)
    (hu : ∀ v ∈ U, v ∈ S ∨ v.val ∣ kwConductor (fixedField a.val) ∨ v ∈ R) :
    ∀ v ∈ priorSupport E (ℓ.comp a.val.val) ∅ U, v ∈ S ∨ v.val ∣ charge a R := by
  intro v hv
  rcases hv with ⟨h | h,_⟩ | h | h
  · exact Or.inl (hb v h)
  · exact Or.inr (covers p hp hG a R v (.inl (divides p hp hG a ℓ v h)))
  · exact False.elim h
  · exact (hu v h).imp_right (covers p hp hG a R v)

end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.divides
#print axioms ECPoints.Exclusion.Pair.charge_dvd
#print axioms ECPoints.Exclusion.Pair.earlier
