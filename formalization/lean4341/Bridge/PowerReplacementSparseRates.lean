import Bridge.PowerReplacementSparseFields
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From the Lemke Oliver–Smith loss to an integral count

The input `LOS` is the numerical conclusion of Lemke Oliver–Smith,
arXiv:2405.08383, Theorem 1.9, specialized to ℚ, a fixed ε, and integral
values of the absolute discriminant bound. The analytic theorem itself and
the characterization of its exceptional fields are external.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 130000
namespace ECPoints.Exclusion.Sparse
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North
open Selmer.Support
open scoped Classical Topology

/-- A positive choice with half the permissible exponent in `BadFields`. -/
def epsilon (D : ℕ) : ℝ := 1 / (24 * (D : ℝ))

variable {D : ℕ}

theorem epsilon_pos (hD : 2 ≤ D) : 0 < epsilon D := by
  have : 0 < D := by omega
  unfold epsilon
  positivity

theorem epsilon_lt_one (hD : 2 ≤ D) : epsilon D < 1 := by
  have hd : (2 : ℝ) ≤ D := by exact_mod_cast hD
  exact (div_lt_one (by linarith : (0 : ℝ) < 24 * D)).2 (by linarith)

theorem epsilon_lt (hD : 2 ≤ D) : epsilon D < 1 / ((12 * D : ℕ) : ℝ) := by
  have hd : (2 : ℝ) ≤ D := by exact_mod_cast hD
  unfold epsilon
  push_cast
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Δ to the power ε(1+δ), times (log Δ)^C, with δ = C/√(log log Δ). -/
def loss (C ε Y : ℝ) : ℝ :=
  Y ^ (ε * (1 + C / Real.sqrt (Real.log (Real.log Y)))) * (Real.log Y) ^ C

def LOS (D : ℕ) (ε : ℝ) (bad : IntermediateField ℚ QB → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 3 ≤ Y →
    ((window D bad Y).card : ℝ) ≤ loss C ε Y

/-- A version with the constant uniform in ε, retaining all real cutoffs. -/
def Uniform (D : ℕ) (bad : ℝ → IntermediateField ℚ QB → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ Δ : ℝ, 3 ≤ Δ →
    ((window D (bad ε) ⌊Δ⌋₊).card : ℝ) ≤ loss C ε Δ

theorem Uniform.specialize {bad : ℝ → IntermediateField ℚ QB → Prop}
    (h : Uniform D bad) (hD : 2 ≤ D) : LOS D (epsilon D) (bad (epsilon D)) := by
  obtain ⟨C,hC,go⟩ := h
  refine ⟨C,hC,fun Y hY => ?_⟩
  simpa only [Nat.floor_natCast] using go (epsilon D) (epsilon_pos hD)
    (epsilon_lt_one hD) (Y : ℝ) (by exact_mod_cast hY)

/-- There is no multiplicative constant left once the exponent is strictly enlarged. -/
theorem loss_le {ε r : ℝ} (C : ℝ) (h : ε < r) :
    ∀ᶠ y : ℝ in atTop, loss C ε y ≤ y ^ r := by
  let s := (r - ε) / 2
  have hs : 0 < s := half_pos (sub_pos.mpr h)
  have hpre : Tendsto (fun y : ℝ => C / Real.sqrt (Real.log (Real.log y))) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).const_div_atTop C
  have expo : Tendsto (fun y : ℝ =>
      ε * (1 + C / Real.sqrt (Real.log (Real.log y)))) atTop (𝓝 ε) := by
    simpa only [add_zero,mul_one] using (hpre.const_add 1).const_mul ε
  have he := expo.eventually (gt_mem_nhds (show ε < r - s by unfold s; linarith))
  have hb := (isLittleO_log_rpow_rpow_atTop C hs).bound zero_lt_one
  filter_upwards [eventually_ge_atTop (1 : ℝ),he,hb] with y hy he' hb'
  have hy' := zero_lt_one.trans_le hy
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hy) C),one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hy'.le s)] at hb'
  apply (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hy he'.le) hb'
    (Real.rpow_nonneg (Real.log_nonneg hy) C) (Real.rpow_nonneg hy'.le _)).trans
  rw [← Real.rpow_add hy',sub_add_cancel]

variable {ε : ℝ} {bad : IntermediateField ℚ QB → Prop}

theorem eventual_count (hD : 2 ≤ D) (hε : ε < 1 / ((12 * D : ℕ) : ℝ))
    (h : LOS D ε bad) :
    ∀ᶠ Y : ℕ in atTop, ((window D bad Y).card : ℚ) ^ (12 * D) ≤ (Y : ℚ) := by
  obtain ⟨C,_,hC⟩ := h
  have hp : ((12 * D : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show 12 * D ≠ 0 by omega)
  have hb := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (loss_le C hε)
  filter_upwards [eventually_ge_atTop (3 : ℕ),hb] with Y hy he
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) ((hC Y hy).trans he) (12 * D)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),one_div,inv_mul_cancel₀ hp,
    Real.rpow_one] at hpow
  exact_mod_cast hpow

theorem start_exists (hD : 2 ≤ D) (hε : ε < 1 / ((12 * D : ℕ) : ℝ))
    (h : LOS D ε bad) :
    ∃ j : ℕ, ∀ Y ≥ edge D j, ((window D bad Y).card : ℚ) ^ (12 * D) ≤ (Y : ℚ) := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp (eventual_count hD hε h)
  have hej : j ≤ edge D j := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (show j ≤ 12 * j * D by nlinarith))
  exact ⟨j,fun Y hY => hj Y (hej.trans hY)⟩

end ECPoints.Exclusion.Sparse

#print axioms ECPoints.Exclusion.Sparse.epsilon_pos
#print axioms ECPoints.Exclusion.Sparse.epsilon_lt_one
#print axioms ECPoints.Exclusion.Sparse.epsilon_lt
#print axioms ECPoints.Exclusion.Sparse.Uniform.specialize
#print axioms ECPoints.Exclusion.Sparse.loss_le
#print axioms ECPoints.Exclusion.Sparse.eventual_count
#print axioms ECPoints.Exclusion.Sparse.start_exists
