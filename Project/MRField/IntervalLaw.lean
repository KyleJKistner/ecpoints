import MRField.Thin

/-!
# A test against every function with values in the unit interval

The first bound uses log-coordinates for the endpoints, the second
specializes to prime norms in (Y,(1+δ)Y].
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

theorem observation_error [IsTotallyComplex K] (hC : 0 < C) (hu : Uniform C) (hz : Lines)
    (hq : IsLocallyConstant q) (sur : Function.Surjective q)
    (hM : Corresponds q ⊥ M) (a : Avoid M R) (hl : 1 ≤ u) (ht : u ≤ t)
    (hn : ∀ g : G, g^n = 1) (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
    |u * observations q n f R u t - (exp t - exp u) * ∑ g, f g| ≤
      2 * multiplier G n M R C * exp (7*t/8) +
        (t-u)*(exp t - exp u)*Fintype.card G := by
  have h₁ (g) := (hf g).1
  have h₂ (g) : |f g| ≤ 1 := by rw [abs_of_nonneg (h₁ _)]; exact (hf g).2
  have h₃ : ∑ g, f g ≤ (Fintype.card G : ℝ) :=
    (sum_le_card_nsmul _ _ 1 (fun g _ => (hf g).2)).trans_eq
      (by rw [card_univ,nsmul_eq_mul,mul_one])
  have he := weighted_interval hC hu hz hq sur hM a hl ht hn f h₂
  have hm := mult_nonneg G n M R hC
  have hd := sub_nonneg.mpr (exp_le_exp.mpr ht)
  have hp : 0 ≤ observations q n f R u t := sum_nonneg (fun p _ => row_nonneg q n f h₁ p)
  refine (deweight (hl.trans ht) (zero_le_one.trans hl) ht hd (sum_nonneg (fun g _ => h₁ g))
    (by positivity) hp (obs_bounds q n f h₁ R ht) he).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (mul_nonneg (sub_nonneg.mpr ht) hd))

def sample (q : GK K →* G) (n : ℕ) [NeZero n] (f : G → ℝ)
    (R : Finset Nat.Primes) (Y δ : ℝ) :=
  observations q n f R (log Y) (log ((1+δ)*Y))

def remainder (G : Type) [Fintype G] (n : ℕ) (M : Type) [Field M] [NumberField M]
    (R : Finset Nat.Primes) (C Y δ : ℝ) :=
  4 * multiplier G n M R C * exp (-log Y / 8) / δ + δ * Fintype.card G

theorem interval_law [IsTotallyComplex K] (hC : 0 < C) (hu : Uniform C) (hz : Lines)
    (hq : IsLocallyConstant q) (sur : Function.Surjective q)
    (hM : Corresponds q ⊥ M) (a : Avoid M R)
    {Y δ : ℝ} (hy : 0 < Y) (hl : 1 ≤ log Y) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hn : ∀ g : G, g^n = 1) (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
    |log Y * sample q n f R Y δ - (δ*Y) * ∑ g, f g| ≤
      remainder G n M R C Y δ * (δ*Y) := by
  have ht : log Y ≤ log ((1+δ)*Y) :=
    log_le_log hy (le_mul_of_one_le_left hy.le (by linarith))
  have he := observation_error hC hu hz hq sur hM a hl ht hn f hf
  have hy' : 0 < (1+δ)*Y := by positivity
  have hb : exp (log ((1+δ)*Y)) - exp (log Y) = δ*Y := by
    rw [exp_log hy',exp_log hy]
    ring
  rw [hb] at he
  have hm := mult_nonneg G n M R hC
  have ht' : log ((1+δ)*Y) - log Y ≤ δ := by
    rw [log_mul (by positivity) hy.ne']
    linarith [log_le_sub_one_of_pos (show 0 < 1+δ by positivity)]
  have hx : exp (7 * log ((1+δ)*Y) / 8) ≤ (2*Y)*exp (-log Y/8) := by
    rw [show 7 * log ((1+δ)*Y) / 8 = log ((1+δ)*Y) + -log ((1+δ)*Y)/8 by ring,
        exp_add,exp_log hy']
    gcongr <;> linarith
  apply he.trans
  calc
    _ ≤ 2 * multiplier G n M R C * ((2*Y)*exp (-log Y/8)) + δ*(δ*Y)*Fintype.card G := by
      gcongr
    _ = _ := by unfold remainder; field_simp; ring

end MRField.Frobenius
#print axioms MRField.Frobenius.interval_law
