import Bridge.PowerReplacementModeOrder

/-!
# Cancellation of the main terms of the two single-mode counts

A power of a mode is again one mode. Its field has the same degree bound.
For the trivial mode use the exact totient rather than two error terms.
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

open ECPoints.Curve.Record
variable (hk : k ≤ n)

def SingleErrors (hk : k ≤ n) (c K X t : ℝ) : Prop :=
  |((primes p S n t).card : ℝ) - primeMain t / Nat.totient (p.val ^ (n+1))| ≤
    K * endpointLoss c X t ∧
  ∀ u : Nat.Primes → ℕ,
    |((modePrimes E p k S n B u 1 t).card : ℝ) -
      primeMain t / Nat.totient (p.val ^ (n+1)) * quietMass E p n /
      modeSize p k n B hk u| ≤ K * endpointLoss c X t

def cost : ℝ := ((p.val ^ (n+1) : ℕ) : ℝ) + ((p.val ^ n : ℕ) : ℝ)

theorem cost_pos : 0 < cost p n := by
  exact add_pos (Nat.cast_pos.mpr (pow_pos p.property.pos _))
    (Nat.cast_pos.mpr (pow_pos p.property.pos _))

theorem total_error {x μ δ : ℝ} (h :
    |x - μ / Nat.totient (p.val ^ (n+1))| ≤ δ) :
    |x * Nat.totient (p.val ^ (n+1)) - μ| ≤ cost p n * δ := by
  have hp : 0 < (Nat.totient (p.val ^ (n+1)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos p.property.pos _))
  have le : (Nat.totient (p.val ^ (n+1)) : ℝ) ≤ cost p n :=
    (Nat.cast_le.mpr (Nat.totient_le _)).trans (le_add_of_nonneg_right (by positivity))
  have b := mul_le_mul h le hp.le ((abs_nonneg _).trans h)
  rwa [← abs_of_pos hp,← abs_mul,sub_mul,abs_of_pos hp,div_mul_cancel₀ _ hp.ne',mul_comm δ] at b

theorem cancel_error (d : ℕ) {x y μ δ : ℝ}
    (hx : |x - μ / ((p.val ^ (d+1) : ℕ) : ℝ)| ≤ δ)
    (hy : |y - μ / ((p.val ^ d : ℕ) : ℝ)| ≤ δ) :
    |x * ((p.val ^ (n+1) : ℕ) : ℝ) - y * ((p.val ^ n : ℕ) : ℝ)| ≤ cost p n * δ := by
  have hp : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hc : μ / ((p.val ^ (d+1) : ℕ) : ℝ) * ((p.val ^ (n+1) : ℕ) : ℝ) =
      μ / ((p.val ^ d : ℕ) : ℝ) * ((p.val ^ n : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ,pow_succ]
    field_simp
  have h₁ := mul_le_mul_of_nonneg_right hx
    (Nat.cast_nonneg (α := ℝ) (p.val ^ (n+1)))
  have h₂ := mul_le_mul_of_nonneg_right hy
    (Nat.cast_nonneg (α := ℝ) (p.val ^ n))
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (p.val ^ (n+1))),← abs_mul,sub_mul,hc,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (p.val ^ (n+1)))] at h₁
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (p.val ^ n)),← abs_mul,sub_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (p.val ^ n))] at h₂
  rw [cost,mul_comm _ δ,mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ (by rw [abs_sub_comm]; exact h₂))

theorem scale_primes (u : Nat.Primes → ℕ) (e : ℕ) (t : ℝ) :
    modePrimes E p k S n B (scaleMode e u) 1 t = modePrimes E p k S n B u e t := by
  unfold modePrimes
  apply Finset.filter_congr
  intro q _
  rw [pow_one,scale_value]

theorem zero_primes (t : ℝ) :
    modePrimes E p k S n B 0 1 t = quiet E p S n t := by
  apply Finset.filter_true_of_mem
  intro q _
  simp [Mode.value]

theorem zero_size : modeSize p k n B hk 0 = 1 := by
  apply Subgroup.card_eq_one.mpr
  apply bot_unique
  rintro _ ⟨g,rfl⟩
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Units.ext
  rw [Mode.character_eq,Subgroup.coe_one,Units.val_one]
  simp [Mode.value]

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.total_error
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.cancel_error
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.scale_primes
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.zero_size
