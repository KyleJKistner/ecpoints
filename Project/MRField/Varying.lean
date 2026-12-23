import MRField.Conditioned
import MRField.Budget

/-!
# Conditional Frobenius law uniformly over the growing family

Only the degree of the base field and the group exponent need be
fixed. The extension degree and the log of the product of discarded
primes may be exponential in the number of bands.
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

open Filter Euler OAI.NumberTheory.RankCircuits
variable {H W Y : ℝ} {i J : ℕ}

theorem poly_cost (sur : Function.Surjective q) (hM : Corresponds q ⊥ M)
    (a : Avoid M R) {D : ℝ} (hD : 2 ≤ D)
    (hg : (Fintype.card G:ℝ) ≤ D) (hd : (Module.finrank ℚ K:ℝ) ≤ D)
    (hu : rdLog K ≤ D) (hc : constant ≤ D)
    (hp : primeCost R ≤ D) (hr : (R.card:ℝ) ≤ D) (n : ℕ) [NeZero n] :
    4 * multiplier G n M R constant ≤ D^(2*n+13) := by
  have hg' : 1 ≤ (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have he : multiplier G n M R constant =
      envelope G n M R constant * Fintype.card G := by
    unfold multiplier envelope loss
    ring
  have hb : 4 * baseEnvelope K G n R constant ≤ D^(2*n+12) :=
    Budget.polynomial hD hg' (Nat.cast_nonneg _) (rdLog_nonneg _) constant_pos.le
      (primeCost_nonneg _) (Nat.cast_nonneg _) hg hd hu hc hp hr n
  rw [he,← mul_assoc,pow_succ]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left
    (envelope_bound sur hM a constant_pos) (by norm_num : (0:ℝ) ≤ 4)).trans hb)
    hg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)

theorem varying (K : IntermediateField ℚ ℂ) [NumberField K] [IsTotallyComplex K]
    (n : ℕ) [NeZero n] (hh : 2 ≤ H) (hj : 0 < J) (hw : 2 ≤ W) :
    ∀ᶠ i : ℕ in atTop, ∀ (Y : ℝ), edge H (i/J) ≤ Y →
      ∀ (G : Type) [Group G] [Fintype G] (q : GK K →* G),
      IsLocallyConstant q → Function.Surjective q → (∀ g : G, g^n = 1) →
      (Fintype.card G:ℝ) ≤ W^i →
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M], Corresponds q ⊥ M →
        ∀ (R : Finset Nat.Primes), Avoid M R → primeCost R ≤ W^i → (R.card:ℝ) ≤ W^i →
        ∀ (S : Finset G), S.Nonempty → ∀ (f : G → ℝ), (∀ g, 0 ≤ f g ∧ f g ≤ 1) →
        let Z := sample q n (test S (fun _ => 1)) R Y (width i)
        width i * Y * S.card / 2 ≤ log Y * Z ∧ 0 < Z ∧
        |sample q n (test S f) R Y (width i) / Z - (∑ g ∈ S, f g) / S.card| ≤ 8*width i := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le hw)
  filter_upwards [Budget.budget hh hj (one_lt_two.trans_le hw).le (2*n+13),
    Budget.slope_limit hh hj 1 zero_le_one,ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (Module.finrank ℚ K : ℝ)),
    ht.eventually (eventually_ge_atTop (rdLog K)),ht.eventually (eventually_ge_atTop constant),
    eventually_ge_atTop 1] with i hi hl hw' hd hu hc hi' Y hY G _ _ q hq sur hn hg M _ hM R ha hp hr S hS f hf
  have hy : 0 < edge H (i/J) := by
    have : 0 < H := by linarith
    unfold edge; positivity
  have hy' := hy.trans_le hY
  have hl' : 1 ≤ log Y := by
    have hi₀ : (1:ℝ) ≤ i := by exact_mod_cast hi'
    linarith [log_le_log hy hY]
  have hw₁ : width i ≤ 1/4 := by
    have hp : (2:ℝ) ≤ 2^i := le_self_pow₀ one_le_two (by omega)
    rw [width,inv_pow]
    have hp' : (8:ℝ) ≤ (2^i:ℝ)^3 := by
      exact (show (8:ℝ) = 2^3 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hp _)
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 8) hp').trans (by norm_num)
  apply conditioned hq sur hM ha hy' hl' (width_pos i) hw₁ hn _ S hS f hf
  exact (mul_le_mul_of_nonneg_right (poly_cost sur hM ha hw' hg hd hu hc hp hr n)
    (exp_pos _).le).trans (hi _ hY)

end MRField.Frobenius
#print axioms MRField.Frobenius.varying
