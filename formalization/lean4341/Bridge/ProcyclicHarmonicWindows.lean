import Bridge.ProcyclicHarmonicTelescoping
import OAI.NumberTheory.BSD.RADCOM.ST.LogDensity

/-!
# Reciprocal-prime sums from log-window density

A density for log(q)/q in unit log windows gives the asymptotic
for 1/q up to an arbitrary real endpoint.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical


open OAI.NumberTheory.BSD.RADCOM

def initial (y : ℝ) := logWindow 0 (Set.Ioc 0 y)
def segment (y : ℝ) := logWindow y (Set.Ioc 0 1)

theorem mem_initial {y : ℝ} {q : Nat.Primes} :
    q ∈ initial y ↔ logPrime q ≤ y := by
  rw [initial,mem_logWindow bddAbove_Ioc,Set.mem_Ioc,sub_zero,and_iff_right (logPrime_pos q)]

theorem mem_segment {y : ℝ} {q : Nat.Primes} :
    q ∈ segment y ↔ y < logPrime q ∧ logPrime q ≤ y+1 := by
  rw [segment,mem_logWindow bddAbove_Ioc,Set.mem_Ioc,sub_pos,sub_le_iff_le_add,add_comm 1]

theorem initial_mono : Monotone initial := by
  intro x y h q hq
  exact mem_initial.mpr ((mem_initial.mp hq).trans h)

theorem initial_diff (y : ℝ) : initial (y+1) \ initial y = segment y := by
  ext q
  rw [Finset.mem_sdiff,mem_initial,mem_initial,not_le,mem_segment,and_comm]

def primitive (w : Nat.Primes → ℝ) (y : ℝ) :=
  ∑ q ∈ initial y, w q / logPrime q

variable {w : Nat.Primes → ℝ} (pos : ∀ q, 0 ≤ w q) {d : ℝ}

theorem increment (w : Nat.Primes → ℝ) (y : ℝ) :
    primitive w (y+1) - primitive w y = ∑ q ∈ segment y, w q / logPrime q := by
  rw [primitive,primitive,← initial_diff]
  exact (sum_sdiff_eq_sub (initial_mono (le_add_of_nonneg_right zero_le_one))).symm

include pos
theorem primitive_nonneg (y : ℝ) : 0 ≤ primitive w y :=
  sum_nonneg fun q _ => div_nonneg (pos q) (logPrime_pos q).le

theorem primitive_mono : Monotone (primitive w) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (initial_mono h)
    (fun q _ _ => div_nonneg (pos q) (logPrime_pos q).le)


theorem increment_bounds {y : ℝ} (hy : 0 ≤ y) :
    y/(y+1) * (∑ q ∈ segment y, w q) ≤ y * (primitive w (y+1)-primitive w y) ∧
    y * (primitive w (y+1)-primitive w y) ≤ ∑ q ∈ segment y, w q := by
  rw [increment,mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro q hq
    rw [div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg hy (pos q))
      (logPrime_pos q) (mem_segment.mp hq).2
  · apply sum_le_sum
    intro q hq
    rw [← mul_div_assoc,div_le_iff₀ (logPrime_pos q),mul_comm]
    exact mul_le_mul_of_nonneg_left (mem_segment.mp hq).1.le (pos q)

theorem harmonic_limit (density : LogDensity w d) :
    Tendsto (fun y => primitive w y / Real.log y) atTop (𝓝 d) := by
  have h : Tendsto (fun y => ∑ q ∈ segment y, w q) atTop (𝓝 d) := by
    simpa only [segment,sub_zero,one_mul] using density.tendsto_Ioc zero_le_one
  have down := next_ratio.mul h
  rw [one_mul] at down
  exact logarithmic_limit (primitive_nonneg pos) (primitive_mono pos)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' down h
      ((eventually_ge_atTop (0:ℝ)).mono fun _ hy => (increment_bounds pos hy).1)
      ((eventually_ge_atTop (0:ℝ)).mono fun _ hy => (increment_bounds pos hy).2))

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.increment
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.increment_bounds
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.harmonic_limit
