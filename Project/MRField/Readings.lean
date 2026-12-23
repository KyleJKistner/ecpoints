import MRField.Pruned

/-!
# Prime samples with a uniformly chosen prolongation

The multiplicity of each degree-one base prime is the size of the
finite quotient, before the subsequent choice of unit power.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Frobenius
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Prime.PIT Local IntermediateField Finset
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : Nat.Primes} {G : Type} [Group G]

variable {M : IntermediateField ℚ ℂ} [NumberField M] {q : GK K →* G}
open Real NumberField OAI.NumberTheory.RankCircuits.PNT ZetaPrime

variable [Fintype G] {R : Finset Nat.Primes} {t : ℝ}

abbrev Ticket (K : IntermediateField ℚ ℂ) [NumberField K] (G : Type)
    (R : Finset Nat.Primes) (t : ℝ) :=
  Σ p : ↥(primesLE t \ R), ↥(ones K p.val) × G

def Avoid (K : IntermediateField ℚ ℂ) (R : Finset Nat.Primes) :=
  ∀ p : Nat.Primes, p ∉ R → Clear K p

omit [NumberField K] [NumberField L] in
theorem Avoid.below (a : Avoid L R) (h : K ≤ L) : Avoid K R :=
  fun p hp => (a p hp).below h

def draw (q : GK K →* G) (a : Avoid K R) (s : Ticket K G R t) :=
  read q (a s.1 (mem_sdiff.mp s.1.prop).2) s.2.1 s.2.2

def weight (t : ℝ) (s : Ticket K G R t) : ℝ := exp (-t) * logp s.1.val

theorem read_count (sur : Function.Surjective q)
    (a : Avoid K R) (b : Avoid L R) {H : Subgroup G} (h : Corresponds q H L) (t : ℝ) :
    (∑ s : Ticket K G R t with draw q a s ∈ H, weight t s) =
      Nat.card H * (exp (-t) * pruned L R t) := by
  rw [sum_filter,Fintype.sum_sigma,pruned,mul_sum,mul_sum,← Finset.sum_attach (primesLE t \ R)]
  apply sum_congr Finset.attach_eq_univ.symm
  intro p _
  have hu := a p (mem_sdiff.mp p.prop).2
  have hu' := b p (mem_sdiff.mp p.prop).2
  rw [Fintype.sum_prod_type]
  refine (count h sur hu hu' (exp (-t) * logp p.val)).trans ?_
  ring

theorem read_error [IsTotallyComplex K] {C : ℝ} (hC : 0 < C) (hu : Uniform C)
    (hz : ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L], OnLine L)
    (hq : IsLocallyConstant q) (sur : Function.Surjective q)
    (hM : Corresponds q ⊥ M) (a : Avoid M R) (ht : 1 ≤ t) (H : Subgroup G) :
    |(∑ s : Ticket K G R t with draw q (a.below hM.1) s ∈ H, weight t s) -
      (1:ℝ) * Nat.card H| ≤ Fintype.card G * cost M R C t := by
  obtain ⟨E,hE,h⟩ := intermediate hq H
  have hm := between hM h
  have : IsTotallyComplex E := inherit h.1
  rw [read_count sur _ (a.below hm) h,one_mul,← mul_sub_one,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (Nat.card H))]
  exact mul_le_mul (Nat.cast_le.mpr (by rw [← CyclicTests.card_members]; exact card_le_univ _))
    (relative_cost hC hu hm R (hz E) ht) (abs_nonneg _) (Nat.cast_nonneg _)

end MRField.Frobenius
#print axioms MRField.Frobenius.read_error
