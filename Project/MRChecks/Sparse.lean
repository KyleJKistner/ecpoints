import MRChecks.Copies
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Excluding all large exceptional subfields of any trial

Work with bands [2^(2 m d j), 2^(2 m d (j+1))). Here m is twice the
number of copies in Copies.weighted and d is the exponent in the bound
D ≤ B N^d for the discriminant in terms of the norm of the support.
The bound on the number of fields in a band is an input.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Sparse
open MeasureTheory Finset Filter
open scoped BigOperators Topology

variable {m d : ℕ} {C B H L : ℝ}

/-- The probability for a single bad field is bounded by H / R in the
range D ≥ R^(m*d). -/
theorem individual (x N D R : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ B)
    (hr : 0 < R) (hn : 0 ≤ N)
    (md : m*d ≠ 0)
    (support : x^m * N ≤ C) (disc : D ≤ B * N^d)
    (band : R^(m*d) ≤ D) (constant : B * C^d ≤ H^(m*d)) (hh : 0 ≤ H) :
    x ≤ H / R := by
  apply (le_div_iff₀ hr).mpr
  apply le_of_pow_le_pow_left₀ md hh
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (band.trans disc) (by positivity)).trans
  rw [← mul_assoc,mul_comm (x ^ (m*d)),mul_assoc,pow_mul,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) support d) hb).trans constant

theorem sum_bands (j k : ℕ) :
    (∑ i ∈ range k, (1 / (2:ℝ)^(j+i))) ≤ 2 / (2:ℝ)^j := by
  induction k generalizing j with
  | zero => simp; positivity
  | succ k ih =>
    rw [sum_range_succ']
    have eq : (∑ i ∈ range k, 1 / (2:ℝ)^(j + (i+1))) =
        ∑ i ∈ range k, 1 / (2:ℝ)^(j+1+i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show j + (i+1) = j+1+i from by omega]
    rw [eq,Nat.add_zero]
    apply (add_le_add_left (ih (j+1)) _).trans
    rw [pow_succ]
    apply le_of_eq
    field_simp
    ring

variable {Ω U : Type} {s : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ]
    (events : U → Set Ω) (fields : ℕ → Finset U)

omit [IsFiniteMeasure μ] in
theorem one_band (j : ℕ) (hh : 0 ≤ H)
    (count : ((fields j).card : ℝ) ≤ L * 2^j)
    (rare : ∀ u ∈ fields j, μ.real (events u) ≤ H / ((2:ℝ)^j)^2) :
    μ.real (⋃ u ∈ fields j, events u) ≤ (L * H) * (1 / 2^j) := by
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (sum_le_sum rare).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ H / ((2:ℝ)^j)^2)).trans
  apply le_of_eq
  field_simp

/-- No conditioning on the histories that led to a possible failure.
The union can cover any number of adaptive exposures. -/
theorem all_bands (D N : U → ℝ) (j k : ℕ) (bad : Set Ω)
    (hb : 0 ≤ B) (hh : 0 ≤ H) (hl : 0 ≤ L) (md : m*d ≠ 0)
    (constant : B * C^d ≤ H^(m*d))
    (covers : bad ⊆ ⋃ i ∈ range k, ⋃ u ∈ fields (j+i), events u)
    (count : ∀ i ∈ range k, ((fields (j+i)).card : ℝ) ≤ L * 2^(j+i))
    (data : ∀ i ∈ range k, ∀ u ∈ fields (j+i),
      0 ≤ N u ∧ μ.real (events u) ^ m * N u ≤ C ∧ D u ≤ B * (N u)^d ∧
      (((2:ℝ)^(j+i))^2)^(m*d) ≤ D u) :
    μ.real bad ≤ L * H * (2 / 2^j) := by
  apply (measureReal_mono covers (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  have total := mul_le_mul_of_nonneg_left (sum_bands j k) (mul_nonneg hl hh)
  rw [mul_sum] at total
  apply le_trans _ total
  apply sum_le_sum
  intro i hi
  apply one_band μ events fields _ hh (count i hi)
  intro u hu
  obtain ⟨nn,sp,di,ba⟩ := data i hi u hu
  exact individual _ _ _ _ measureReal_nonneg hb (by positivity) nn md sp di ba constant hh

theorem decay (H L : ℝ) :
    Tendsto (fun j : ℕ => L * H * (2 / 2^j)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  simpa using (tendsto_const_nhds (x := L * H)).mul
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop h)

end MRChecks.Sparse
#print axioms MRChecks.Sparse.all_bands
#print axioms MRChecks.Sparse.decay
