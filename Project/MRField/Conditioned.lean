import MRField.Effective

/-!
# Conditioning on an arbitrarily small nonempty subset of a varying quotient

Retaining the mass of the test in the deweighting bound avoids a factor
of the reciprocal probability of the conditioning event.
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

variable {Y δ D : ℝ}

theorem fine_error [IsTotallyComplex K]
    (hq : IsLocallyConstant q) (sur : Function.Surjective q)
    (hM : Corresponds q ⊥ M) (a : Avoid M R)
    (hy : 0 < Y) (hl : 1 ≤ log Y) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hn : ∀ g : G, g^n = 1)
    (hs : 4 * multiplier G n M R constant * exp (-log Y/8) ≤ δ^2)
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) (h₁ : 1 ≤ D) (hD : ∑ g, f g ≤ D) :
    |log Y * sample q n f R Y δ - (δ*Y) * ∑ g, f g| ≤ (2*δ)*(δ*Y*D) := by
  have ht : log Y ≤ log ((1+δ)*Y) :=
    log_le_log hy (le_mul_of_one_le_left hy.le (by linarith))
  have h₀ (g) := (hf g).1
  have h₂ (g) : |f g| ≤ 1 := by rw [abs_of_nonneg (h₀ _)]; exact (hf g).2
  have hm := mult_nonneg G n M R constant_pos
  have he := weighted_interval constant_pos uniform_theta.choose_spec.2 lines_proof
    hq sur hM a hl ht hn f h₂
  have hp : 0 ≤ observations q n f R (log Y) (log ((1+δ)*Y)) :=
    sum_nonneg (fun p _ => row_nonneg q n f h₀ p)
  have hb := deweight (hl.trans ht) (zero_le_one.trans hl) ht
    (sub_nonneg.mpr (exp_le_exp.mpr ht)) (sum_nonneg (fun g _ => h₀ g))
    (by positivity) hp (obs_bounds q n f h₀ R ht) he
  have hy' : 0 < (1+δ)*Y := by positivity
  have hi : exp (log ((1+δ)*Y)) - exp (log Y) = δ*Y := by
    rw [exp_log hy',exp_log hy]
    ring
  rw [hi] at hb
  have ht' : log ((1+δ)*Y) - log Y ≤ δ := by
    rw [log_mul (by positivity) hy.ne']
    linarith [log_le_sub_one_of_pos (show 0 < 1+δ by positivity)]
  have hx : exp (7 * log ((1+δ)*Y) / 8) ≤ (2*Y)*exp (-log Y/8) := by
    rw [show 7 * log ((1+δ)*Y) / 8 = log ((1+δ)*Y) + -log ((1+δ)*Y)/8 by ring,
        exp_add,exp_log hy']
    gcongr <;> linarith
  refine hb.trans ?_
  have hn₀ := sum_nonneg (s := univ) (fun g _ => h₀ g)
  calc
    _ ≤ 2 * multiplier G n M R constant * ((2*Y)*exp (-log Y/8)) + δ*(δ*Y)*D := by
      gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hs hy.le,
        mul_le_mul_of_nonneg_right h₁ (show 0 ≤ δ^2*Y by positivity)]

def test (S : Finset G) (f : G → ℝ) (g : G) : ℝ := if g ∈ S then f g else 0

theorem sum_test (S : Finset G) (f : G → ℝ) : ∑ g, test S f g = ∑ g ∈ S, f g := by
  simp [test,← sum_filter]

theorem conditioned [IsTotallyComplex K]
    (hq : IsLocallyConstant q) (sur : Function.Surjective q)
    (hM : Corresponds q ⊥ M) (a : Avoid M R)
    (hy : 0 < Y) (hl : 1 ≤ log Y) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hn : ∀ g : G, g^n = 1)
    (hs : 4 * multiplier G n M R constant * exp (-log Y/8) ≤ δ^2)
    (S : Finset G) (hS : S.Nonempty)
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
    let Z := sample q n (test S (fun _ => 1)) R Y δ
    δ * Y * S.card / 2 ≤ log Y * Z ∧ 0 < Z ∧
    |sample q n (test S f) R Y δ / Z - (∑ g ∈ S, f g) / S.card| ≤ 8*δ := by
  have hc : 1 ≤ (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  have h₀ (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
      ∑ g ∈ S, f g ≤ (S.card : ℝ) :=
    (sum_le_card_nsmul _ _ 1 (fun g _ => (hf g).2)).trans_eq (by simp)
  have hb (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
      |log Y * sample q n (test S f) R Y δ - (δ*Y) * ∑ g ∈ S, f g| ≤
        (2*δ)*(δ*Y*S.card) := by
    rw [← sum_test]
    refine fine_error hq sur hM a hy hl hd (by linarith) hn hs (test S f) ?_ hc
      (by rw [sum_test]; exact h₀ f hf)
    intro g
    unfold test
    split
    · exact hf g
    · exact ⟨le_rfl,zero_le_one⟩
  have he := hb (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  rw [sum_const,nsmul_eq_mul,mul_one] at he
  have h := compare_ratios (zero_lt_one.trans_le hl) (mul_pos hd hy)
    (zero_lt_one.trans_le hc) (sum_nonneg (fun g _ => (hf g).1)) (h₀ f hf)
    (by positivity) (by linarith) (hb f hf) he
  rw [show 4*(2*δ) = 8*δ by ring] at h
  exact h

end MRField.Frobenius
#print axioms MRField.Frobenius.conditioned
