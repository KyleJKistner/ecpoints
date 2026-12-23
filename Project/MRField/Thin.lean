import MRField.Row

/-!
# Removing the logarithmic weights inside short intervals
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

open CyclicTests
variable [Fintype G] {R : Finset Nat.Primes} {n : ℕ} [NeZero n] {C t u : ℝ}

def segment (R : Finset Nat.Primes) (u t : ℝ) :=
  (primesLE t \ R) \ (primesLE u \ R)

theorem mem_segment : p ∈ segment R u t ↔ u < logp p ∧ logp p ≤ t ∧ p ∉ R := by
  simp only [segment,mem_sdiff,mem_primesLE,← not_le]
  tauto

def observations (q : GK K →* G) (n : ℕ) [NeZero n] (f : G → ℝ)
    (R : Finset Nat.Primes) (u t : ℝ) :=
  ∑ p ∈ segment R u t, row q n f p

theorem row_nonneg (q : GK K →* G) (n : ℕ) [NeZero n] (f : G → ℝ)
    (hf : ∀ g, 0 ≤ f g) (p : Nat.Primes) : 0 ≤ row q n f p := by
  unfold row
  split
  · apply sum_nonneg
    intro v _
    apply sum_nonneg
    intro x _
    exact div_nonneg (sum_nonneg fun _ _ => hf _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem obs_bounds (q : GK K →* G) (n : ℕ) [NeZero n] (f : G → ℝ) (hf : ∀ g, 0 ≤ f g)
    (R : Finset Nat.Primes) (ht : u ≤ t) :
    u * observations q n f R u t ≤ weighted q n f R t - weighted q n f R u ∧
    weighted q n f R t - weighted q n f R u ≤ t * observations q n f R u t := by
  have hs : primesLE u \ R ⊆ primesLE t \ R := by
    intro p hp
    obtain ⟨hu,hp⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨mem_primesLE.mpr ((mem_primesLE.mp hu).trans ht),hp⟩
  rw [weighted,weighted,← sum_sdiff_eq_sub hs,observations,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
      (mem_segment.mp hp).1.le (row_nonneg q n f hf p),
    sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
      (mem_segment.mp hp).2.1 (row_nonneg q n f hf p)⟩

theorem deweight {A D E P S : ℝ} (ht : 1 ≤ t) (hu₀ : 0 ≤ u) (hut : u ≤ t)
    (hd : 0 ≤ D) (hs : 0 ≤ S) (hb : 0 ≤ E) (hp : 0 ≤ P)
    (h : u*P ≤ A ∧ A ≤ t*P) (he : |A-D*S| ≤ E) :
    |u*P - D*S| ≤ E + (t-u)*D*S := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  rw [abs_le]
  constructor
  · by_cases hc : P ≤ D*S
    · nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hut)]
    · have h' : u * P ≥ D*S - (t-u)*D*S := by
        have hm := mul_le_mul_of_nonneg_right (show 1 - (t-u) ≤ u by linarith) (mul_nonneg hd hs)
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hc) hu₀]
      linarith
  · have := mul_nonneg (mul_nonneg (sub_nonneg.mpr hut) hd) hs
    linarith

theorem weighted_interval [IsTotallyComplex K] (hC : 0 < C) (hu : Uniform C) (hz : Lines)
    (hq : IsLocallyConstant q) (sur : Function.Surjective q)
    (hM : Corresponds q ⊥ M) (a : Avoid M R) (hl : 1 ≤ u) (ht : u ≤ t)
    (hn : ∀ g : G, g^n = 1) (f : G → ℝ) (hf : ∀ g, |f g| ≤ 1) :
    |weighted q n f R t - weighted q n f R u - (exp t - exp u) * ∑ g, f g| ≤
      2 * multiplier G n M R C * exp (7*t/8) := by
  have he := weighted_law hC hu hz hq sur hM a (hl.trans ht) hn f hf
  have he' := weighted_law hC hu hz hq sur hM a hl hn f hf
  have h₀ := mult_nonneg G n M R hC
  rw [sub_mul,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add he he').trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show 7*u/8 ≤ 7*t/8 by linarith)) h₀]

end MRField.Frobenius
#print axioms MRField.Frobenius.weighted_interval
