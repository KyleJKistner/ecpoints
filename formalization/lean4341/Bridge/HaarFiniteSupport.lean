import Bridge.HaarFiniteBounded
/-!
# Tame support of an arbitrary bounded character

The product of primes away from p with nonidentity label divides every
admissible modulus. This makes the sample independent of a choice of modulus.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8200

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] {S : PrimeSet} {X : ℝ}

open ECPoints.Global.NorthBridge

variable (p : Nat.Primes) (f : GQ →* G) (lc : IsLocallyConstant f)

def active : Finset Nat.Primes :=
  (eventually_cofinite.mp (unramified_eventually f lc)).toFinset.filter
    (fun q => q ≠ p ∧ read f q ≠ 1)

theorem active_iff (q : Nat.Primes) : q ∈ active p f lc ↔ q ≠ p ∧ read f q ≠ 1 := by
  rw [active,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply (eventually_cofinite.mp (unramified_eventually f lc)).mem_toFinset.mpr
  exact fun he => h.2 (he (lift q) (lift_mem q))

def indices : Finset ℕ := (active p f lc).image Subtype.val

theorem prime_indices (a : ℕ) (ha : a ∈ indices p f lc) : Nat.Prime a := by
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
  exact q.property

theorem indices_iff (q : Nat.Primes) : q.val ∈ indices p f lc ↔ q ≠ p ∧ read f q ≠ 1 := by
  rw [← active_iff p f lc,indices]
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := Finset.mem_image.mp h
    exact (Subtype.ext he : r = q) ▸ hr
  · exact fun h => Finset.mem_image_of_mem _ h

def modulus : ℕ := ∏ a ∈ indices p f lc, a

theorem factors_modulus : (modulus p f lc).primeFactors = indices p f lc :=
  Nat.primeFactors_prod (prime_indices p f lc)

theorem mem_modulus (q : Nat.Primes) :
    q.val ∈ (modulus p f lc).primeFactors ↔ q ≠ p ∧ read f q ≠ 1 := by
  rw [factors_modulus,indices_iff]

theorem modulus_pos : 0 < modulus p f lc :=
  Finset.prod_pos (fun a ha => (prime_indices p f lc a ha).pos)

theorem modulus_squarefree : Squarefree (modulus p f lc) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (prime_indices p f lc a ha) (prime_indices p f lc b hb)).mpr hab)
  · exact fun a ha => (prime_indices p f lc a ha).squarefree

theorem modulus_coprime : p.val.Coprime (modulus p f lc) := by
  apply p.property.coprime_iff_not_dvd.mpr
  exact fun hd => ((mem_modulus p f lc p).mp (Nat.mem_primeFactors.mpr
    ⟨p.property,hd,(modulus_pos p f lc).ne'⟩)).1 rfl

theorem modulus_dvd {m : ℕ} (h : Admits f m) : modulus p f lc ∣ m := by
  refine Finset.prod_primes_dvd m (fun a ha => (prime_indices p f lc a ha).prime) ?_
  intro a ha
  let q : Nat.Primes := ⟨a,prime_indices p f lc a ha⟩
  have hq := ((indices_iff p f lc q).mp ha).2
  by_contra hn
  exact hq (read_of_missing_factor h.1 h.2 q
    (fun hq => hn (Nat.dvd_of_mem_primeFactors hq)))

variable [Fintype G] (hG : IsPGroup p.val G)

theorem selected_label (hG : IsPGroup p.val G) (q : ↥(modulus p f lc).primeFactors) :
    read f (prime q) ∈ labels G {p} (prime q) := by
  have h := (mem_modulus p f lc (prime q)).mp q.property
  rw [labels,ite_eq_right (mt Finset.mem_singleton.mp h.1)]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2,read_tame p _ h.1 hG f lc⟩

def extract (hG : IsPGroup p.val G) (h : (modulus p f lc : ℝ) ≤ X) :
    Sample G {p} X :=
  ⟨⟨modulus p f lc,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨modulus_pos p f lc,(Nat.le_floor_iff' (modulus_pos p f lc).ne').mpr h⟩,
    modulus_squarefree p f lc⟩⟩,
    fun q => ⟨read f (prime q),selected_label p f lc hG q⟩⟩

theorem extract_read (h : (modulus p f lc : ℝ) ≤ X) {q : Nat.Primes} (hq : q ≠ p) :
    read (assemble (extract p f lc hG h)) q = read f q := by
  by_cases hm : q.val ∈ (modulus p f lc).primeFactors
  · exact assemble_read (extract p f lc hG h) ⟨q.val,hm⟩
  · have he : read f q = 1 := by
      by_contra hn
      exact hm ((mem_modulus p f lc q).mpr ⟨hq,hn⟩)
    rw [he]
    exact assemble_off (extract p f lc hG h) hm (lift_mem q)

omit [Fintype G] in
theorem modulus_le (h : Bounded f X) : (modulus p f lc : ℝ) ≤ X := by
  obtain ⟨_,m,hm,hx⟩ := h
  exact le_trans (Nat.cast_le.mpr (Nat.le_of_dvd hm.1 (modulus_dvd p f lc hm))) hx

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.modulus_dvd
#print axioms ECPoints.Conductor.HaarFinite.Tame.extract_read
