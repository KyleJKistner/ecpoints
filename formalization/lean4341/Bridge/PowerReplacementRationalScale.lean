import Bridge.PowerReplacementRationalReverse
import Bridge.PowerReplacementSparseIdealScale

/-!
# Uniform error scale for polynomial support budgets

Above the interval cutoff, higher residue degrees and ramification
preserve the very same exponential rate in both directions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open ECPoints.PowerLocal

def rate (c t : ℝ) : ℝ := t * Real.exp (-c * Real.sqrt (Real.log t))

def loss (A : ℕ) (S : Finset Nat.Primes) (K : ℝ) : ℝ :=
  K + 1 + S.card + A / Real.log 2

theorem loss_nonneg (A : ℕ) (S : Finset Nat.Primes) {K : ℝ} (h : 0 ≤ K) :
    0 ≤ loss A S K := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold loss
  positivity

theorem rate_bound (c : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ t ≥ Selected.lower X, 0 ≤ t ∧
      ∀ (A : ℕ) (S : Finset Nat.Primes) (K : ℝ),
      K * rate c t + (Real.sqrt t + S.card + Real.log (X^A) / Real.log 2) ≤
        loss A S K * rate c t := by
  filter_upwards [Sparse.ideal_corrections c, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Limits.lower_top.eventually_ge_atTop 0] with X corr hl lo
  intro t ht
  refine ⟨lo.trans ht,?_⟩
  intro A S K
  obtain ⟨hx,hs⟩ := corr t ht
  have h : Real.log X ≤ rate c t := hx.trans hs
  have hf := mul_le_mul_of_nonneg_left (hl.trans h) (Nat.cast_nonneg (α := ℝ) S.card)
  have hg := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) A))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rw [Real.log_pow,loss,add_mul,add_mul,add_mul,one_mul,div_mul_eq_mul_div]
  change Real.sqrt t ≤ rate c t at hs
  linarith

theorem transfer_rate (c : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ t ≥ Selected.lower X,
      ∀ (D A : ℕ) (S : Finset Nat.Primes) (K : ℝ),
      ∀ M : IntermediateField ℚ QB, ∀ [NumberField M] [IsGalois ℚ M],
      finrank ℚ M ≤ D → ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X^A → Discriminant.radical S M ∣ P →
      (CyclicIdeals M t (K * rate c t) →
        RationalError M t (((D : ℝ)^2 * loss A S K) * rate c t)) ∧
      (RationalError M t (K * rate c t) → CyclicIdeals M t (loss A S K * rate c t)) := by
  filter_upwards [rate_bound c] with X h
  intro t hl D A S K M _ _ hD P hp hx hs
  obtain ⟨ht,hb⟩ := h t hl
  constructor
  · intro hi R hR hg
    rw [mul_assoc]
    exact (prime_error M S hp hx hs ht hD hi R hR hg).trans
      (mul_le_mul_of_nonneg_left (hb A S K) (sq_nonneg _))
  · intro hi H hH _
    exact (cyclic_of_rational M S hp hx hs ht hi H hH).trans
      (mul_le_mul_of_nonneg_left (hb A S K) (Nat.cast_nonneg _))

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.loss_nonneg
#print axioms ECPoints.Exclusion.PrimeIdeals.rate_bound
#print axioms ECPoints.Exclusion.PrimeIdeals.transfer_rate
