import Bridge.CommonHistoryAbsorb
import Bridge.CommonHistoryReinsert
import Bridge.PowerThinMass

/-!
# The gross error fits every sufficiently populated interval
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.TrialBudget
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic

open ECPoints.PowerLocal ECPoints.Exclusion
open Filter Topology
open scoped Topology


open PairSchedule.Packet
open ECPoints.Conductor
variable (p : Nat.Primes) {D : ℕ} (W : RationalLaw D)
    {A C : ℝ} (g d₀ : ℕ)
local notation "H" => Intervals.a
local notation "J" => Intervals.b
local notation "E₀" => losError (effective W) (1/20)

theorem size (X : ℝ) (i : ℕ) : Selected.lower X ≤ H X i :=
  geomEnd_ge_min (Real.exp_pos _) (sq_nonneg _) _

theorem width (X : ℝ) (i : ℕ) : H X i ≤ J X i := by
  have hp : 0 < H X i := (Real.exp_pos _).trans_le (size X i)
  rw [Intervals.b,Intervals.a,geomEnd_succ]
  exact le_mul_of_one_le_left hp.le (le_add_of_nonneg_right (sq_nonneg _))

theorem raw_bound (hA : 0 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ (i n : ℕ) (avoid : Finset Nat.Primes),
      n < g → (avoid.card : ℝ) ≤ A * Real.log X →
      grossError p n avoid (W.error (H X i)) (W.error (J X i)) ≤
        (p.val:ℝ)^g * ((6*D + 2*A) * (H X i * E₀ X)) := by
  filter_upwards [endpoint W,Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hx hl
  intro i n avoid hn havoid
  have hH : 0 < H X i := (Real.exp_pos _).trans_le (size X i)
  have hJ : J X i ≤ 2 * H X i := by
    rw [Intervals.b,Intervals.a,geomEnd_succ]
    apply mul_le_mul_of_nonneg_right _ hH.le
    have hi := inv_le_one_of_one_le₀ hl
    nlinarith [inv_pos.mpr (zero_lt_one.trans_le hl)]
  have hr := (hx (J X i) ((size X i).trans (width X i))).1
  obtain ⟨hl,hs⟩ := hx (H X i) (size X i)
  have he : 0 < E₀ X := Real.exp_pos _
  have hu := hr.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hJ he.le) (Nat.cast_nonneg _))
  have hi := havoid.trans (mul_le_mul_of_nonneg_left hs hA)
  have hp : (Nat.totient (p.val ^ (n+1)) : ℝ) ≤ (p.val:ℝ)^g := by
    exact_mod_cast (Nat.totient_le _).trans (Nat.pow_le_pow_right p.property.pos hn)
  unfold grossError windowError
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (show 2*(W.error (H X i) + W.error (J X i)) +
    (avoid.card:ℝ) + avoid.card ≤ (6*D + 2*A) * (H X i * E₀ X) by linarith only [hl,hu,hi])
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hp (by positivity))


def Fits (p : Nat.Primes) {D : ℕ} (W : RationalLaw D)
    (g d₀ : ℕ) (A C X : ℝ) : Prop :=
  ∀ (i n k : ℕ) (B avoid : Finset Nat.Primes),
    Tame.Thin.enough X i → n < g → k ≤ n →
    (B.card:ℝ) ≤ Real.log (Real.log X) ^ 2 + C → (avoid.card:ℝ) ≤ A * Real.log X →
    0 < primeMass (J X i) - primeMass (H X i) ∧
    (2*(d₀:ℝ)+1)*((p.val:ℝ)^(k+1))^B.card *
      grossError p n avoid (W.error (H X i)) (W.error (J X i)) ≤
      primeMass (J X i) - primeMass (H X i)

theorem fits (hA : 0 ≤ A) : ∀ᶠ X : ℝ in atTop, Fits p W g d₀ A C X := by
  let K := (2*(d₀:ℝ)+1) * (p.val:ℝ)^g * (6*D + 2*A)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [raw_bound p W g hA,absorb p g (C := C) hK (effective_pos W),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with X hx ha hlog
  intro i n k B avoid enough hn hk hB hav
  have hH : 0 < H X i := (Real.exp_pos _).trans_le (size X i)
  have hm : (1/(Real.log X)^4) * H X i ≤ primeMass (J X i) - primeMass (H X i) := by
    change (J X i - H X i) / (Real.log X)^2 ≤ _ at enough
    apply le_trans _ enough
    rw [Intervals.b,Intervals.a,geomEnd_succ]
    exact le_of_eq (by field_simp; ring)
  refine ⟨(by positivity : 0 < (1/(Real.log X)^4) * H X i).trans_le hm,?_⟩
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  have pow : ((p.val:ℝ)^(k+1))^B.card ≤ (p.val:ℝ)^(g*B.card) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp (Nat.mul_le_mul_right _ (Nat.le_trans
      (Nat.succ_le_succ hk) hn))
  refine le_trans ?_ hm
  calc
    _ ≤ (2*(d₀:ℝ)+1)*((p.val:ℝ)^(k+1))^B.card *
        ((p.val:ℝ)^g * ((6*D + 2*A) * (H X i * E₀ X))) :=
      mul_le_mul_of_nonneg_left (hx i n avoid hn hav) (by positivity)
    _ = K * ((p.val:ℝ)^(k+1))^B.card * E₀ X * H X i := by dsimp [K]; ring
    _ ≤ _ := by
      have hc : 0 ≤ E₀ X := (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pow hK) hc).trans
        (ha _ hB)) hH.le

#print axioms fits

end ECPoints.Conductor.HaarFinite.TrialBudget
