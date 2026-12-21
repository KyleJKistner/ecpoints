import Bridge.PowerReplacementRamanujan

/-!
# Exact separation of a silent pivot into places and generators

The cyclotomic level in the set of places uses the full inertia order.
Every contributing place has the same number of marks.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (S : PrimeSet) (n : ℕ) (B : PrimeSet)
local notation "R" => Reading p (k+1) B

def primes (t : ℝ) : PrimeSet :=
  ((Finset.range (⌊t⌋₊ + 1)).subtype Nat.Prime : PrimeSet).filter fun q =>
    q ∉ S ∧ p.val ^ (n+1) ∣ q.val - 1

def quiet (t : ℝ) : PrimeSet :=
  (primes p S n t).filter fun q => MarkedData.width E p q = 0

theorem mem_primes {q : Nat.Primes} {t : ℝ} (ht : 0 ≤ t) :
    q ∈ primes p S n t ↔ (q.val : ℝ) ≤ t ∧ q ∉ S ∧ p.val ^ (n+1) ∣ q.val - 1 := by
  constructor
  · intro h
    obtain ⟨hr,h⟩ := Finset.mem_filter.mp h
    exact ⟨(Nat.le_floor_iff ht).mp
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_subtype.mp hr))),h⟩
  · rintro ⟨h,hq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h))),hq⟩

def generators (C : Subgroup G) : Finset G :=
  Finset.univ.filter fun g : G => Subgroup.zpowers g = C

variable (hc : Nat.card C = p.val ^ (n+1))

include hc in
theorem marked (t : ℝ) :
    Silent.markedBelow S C t = primes p S n t ×ˢ generators C := by
  ext ⟨q,g⟩
  erw [Silent.markedBelow,Finset.mem_filter,Finset.mem_product,Finset.mem_product,
    primes,Finset.mem_filter,generators,Finset.mem_filter]
  simp only [Finset.mem_univ,and_true,true_and]
  by_cases h : Subgroup.zpowers g = C
  · have ho : orderOf g = p.val ^ (n+1) := by rw [← Nat.card_zpowers,h,hc]
    have ne : g ≠ 1 := by
      intro eq
      rw [eq,orderOf_one] at ho
      exact (one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero n)).ne ho
    by_cases hq : q ∈ S
    · simp [labels,hq,h]
    · simp [labels,hq,h,tameInertiaElems,ne,ho]
      intro _
      rfl
  · simp only [h,and_false]

theorem members_card (a : G) : (members a).card = orderOf a := by
  rw [members,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
  exact Nat.card_zpowers a

include hc in
theorem generator_count (cyc : IsCyclic C) :
    (generators C).card = Nat.totient (p.val ^ (n+1)) := by
  obtain ⟨a,rfl⟩ := C.isCyclic_iff_exists_zpowers_eq_top.mp cyc
  rw [Nat.card_zpowers] at hc
  have sub : members (a ^ p.val) ⊆ members a := by
    intro x hx
    rw [mem_members] at hx ⊢
    exact Subgroup.zpowers_le_of_mem ((Subgroup.zpowers a).pow_mem
      (Subgroup.mem_zpowers a) p.val) hx
  rw [generators,generation a p hc,Finset.card_sdiff_of_subset sub,members_card,
    members_card,power_order a p hc,hc,Nat.totient_prime_pow_succ p.property,
    Nat.mul_sub,mul_one,pow_succ]

include hc in
theorem total_count (cyc : IsCyclic C) (t : ℝ) :
    primeTotal G S C t = ((primes p S n t).card : ℝ) * Nat.totient (p.val ^ (n+1)) := by
  rw [primeTotal,marked p S n hc,Finset.card_product,generator_count p n hc cyc,Nat.cast_mul]

def phase (ψ : Frequency R) (q : Nat.Primes) (g : G) : ℂ :=
  ψ (Additive.ofMul (tameReading p k ℓ B (q,g)))

include hc in
theorem sum_quiet (ψ : Frequency R) (t : ℝ) :
    primeMode E p k ℓ S C B ψ t =
      ∑ q ∈ quiet E p S n t, ∑ g ∈ generators C, phase p k ℓ B ψ q g := by
  rw [primeMode,marked p S n hc,Finset.sum_product,quiet,Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : MarkedData.width E p q = 0
  · simp only [hq,ite_true,phase]
  · simp only [hq,ite_false,Finset.sum_const_zero]

include hc in
theorem trivial_count (cyc : IsCyclic C) (t : ℝ) :
    primeMode E p k ℓ S C B 0 t =
      ((quiet E p S n t).card : ℂ) * Nat.totient (p.val ^ (n+1)) := by
  rw [sum_quiet E p k ℓ S n B hc]
  simp [phase,generator_count p n hc cyc]

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.marked
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.total_count
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.sum_quiet
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.trivial_count
