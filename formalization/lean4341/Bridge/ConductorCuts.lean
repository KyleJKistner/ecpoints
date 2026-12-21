import Bridge.ConductorDivisibility
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Analytic conductor cuts and two-copy bounds (`abelian.tex` §1.2–1.3, `elementary.tex` §2.2–2.3)

Builds directly on `Bridge.ConductorDivisibility` to formalize the remaining scalar `D_sum`
analytic cuts needed for the conductor-ordered sampling framework:

1. **Elementary Chebyshev–Mertens upper bounds:**
   - `theta_le`: `∑_{p ≤ N} log p ≤ N * log 4` (from `primorial_le_four_pow`).
   - `sum_prime_inv_Ioc_le`: `∑_{A < p ≤ B} 1 / p ≤ log 4 * (1 / log A + log (log B / log A))`.
   - `sum_prime_inv_le_const_mul_log_log`: `∑_{p ≤ X} 1 / p ≤ C * log (log X)`.
   - `sum_prime_inv_extreme_le`: `∑_{p < T ∨ X^{1/T} < p ≤ X} 1 / p ≤ C * (1 + log T)`.
   - `sum_prime_inv_short_interval_le`: `∑_{a < p ≤ b} 1 / p ≤ ρ + 1 / a` whenever `b ≤ (1 + ρ) a`.
2. **Weighted expectation, event probabilities, and Markov inequality:**
   - `weightedExp`, `eventProb`, `eventProb_markov`, `weightedExp_omega_eq_sum_divProb`.
3. **Prime-factor count cut `ω(m) ≤ T²` (`abelian.tex` #L212) and extreme-prime expectation (`#L209-L210`):**
   - `weightedExp_omega_le_const_mul_log_log`
   - `eventProb_omega_gt_T_sq_tendsto_zero`
   - `weightedExp_extreme_primes_le`
4. **Interval collision cut (`abelian.tex` #L212–218):**
   - `eventProb_interval_collision_le` (for any pairwise-disjoint family of short intervals)
   - `eventProb_geometric_collision_tendsto_zero` (with `ρ = (log X)⁻²`, `H_min = exp((log X)^η)`).
5. **Endpoint-shift cut (`abelian.tex` #L219–220):**
   - `D_sum_div_shift_tendsto_one` (for any `α(X) → 1`)
   - `eventProb_endpoint_shift_tendsto_zero` (for `α(X) = (1 + (log X)⁻²)^(c * T²)`).
6. **Two-copy Cauchy–Schwarz bound (`abelian.tex` #L273–279, `elementary.tex` #L259–261) & large-prime scaling (`elementary.tex` #L235–246):**
   - `two_copy_cauchy_schwarz_le` (for any `θ < 1/2`, and corollary `two_copy_cauchy_schwarz_one_third`)
   - `divProb_large_prime_uniform` (for primes `q ≤ X^(1 - δ₀)`).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology
open scoped BigOperators Classical

/-! ## 1. Elementary Chebyshev–Mertens prime reciprocal upper bounds -/

section Mertens

/-- Chebyshev's `θ(N) = ∑_{p ≤ N} log p`. -/
def chebyshevTheta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ)

lemma chebyshevTheta_nonneg (N : ℕ) : 0 ≤ chebyshevTheta N :=
  Finset.sum_nonneg fun _p hp =>
    Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.pos)

/-- Chebyshev's upper bound `θ(N) ≤ N * log 4` directly from `primorial_le_four_pow`. -/
theorem chebyshevTheta_le (N : ℕ) : chebyshevTheta N ≤ (N : ℝ) * Real.log 4 := by
  have hprim : primorial N ≤ 4 ^ N := primorial_le_four_pow N
  have hprim_pos : (0 : ℝ) < (primorial N : ℝ) := by
    unfold primorial
    have hpos : 0 < ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, p :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    exact_mod_cast hpos
  have hlog_eq : Real.log (primorial N : ℝ) = chebyshevTheta N := by
    unfold primorial chebyshevTheta
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  have hlog_le : Real.log (primorial N : ℝ) ≤ Real.log ((4 ^ N : ℕ) : ℝ) :=
    Real.log_le_log hprim_pos (by exact_mod_cast hprim)
  rw [hlog_eq, Nat.cast_pow, Real.log_pow] at hlog_le
  simpa using hlog_le

private def invMulLog (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * Real.log (n : ℝ))

private lemma invMulLog_pos {n : ℕ} (hn : 2 ≤ n) : 0 < invMulLog n := by
  unfold invMulLog
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  positivity

private lemma invMulLog_anti {n : ℕ} (hn : 2 ≤ n) : invMulLog (n + 1) ≤ invMulLog n := by
  unfold invMulLog
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hle
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact mul_le_mul hle hlog_le hlogn.le (by positivity)

/-- MVT bound: for `n ≥ 3`, `1 / (n * log n) ≤ log (log n) - log (log (n - 1))`. -/
private lemma invMulLog_le_log_log_sub {n : ℕ} (hn : 3 ≤ n) :
    invMulLog n ≤ Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
  let a : ℝ := ((n - 1 : ℕ) : ℝ)
  let b : ℝ := (n : ℝ)
  have ha_ge2 : (2 : ℝ) ≤ a := by
    dsimp only [a]
    exact_mod_cast (by omega : 2 ≤ n - 1)
  have hab : a < b := by
    have h1 : a + 1 = b := by
      dsimp only [a, b]
      have : (n - 1 : ℕ) + 1 = n := by omega
      exact_mod_cast this
    linarith
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun t => Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
    intro x hx
    have hx_gt1 : 1 < x := lt_of_lt_of_le (by linarith : (1 : ℝ) < a) hx.1
    have hlogx : 0 < Real.log x := Real.log_pos hx_gt1
    have h1 : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log (by linarith)
    have h2 : HasDerivAt (fun t => Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x :=
      (Real.hasDerivAt_log hlogx.ne').comp x h1
    convert h2 using 1
    field_simp [(by linarith : x ≠ 0), hlogx.ne']
  have hcont : ContinuousOn (fun t => Real.log (Real.log t)) (Set.Icc a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t => Real.log (Real.log t)) (1 / (x * Real.log x)) x :=
    fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log (Real.log t))
    (fun x => 1 / (x * Real.log x)) hab hcont hdiff
  have hba : b - a = 1 := by
    dsimp only [a, b]
    have : (n - 1 : ℕ) + 1 = n := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
    linarith
  rw [hba, div_one] at hmv
  rw [← hmv]
  unfold invMulLog
  have hc_gt1 : 1 < c := lt_of_lt_of_le (by linarith : (1 : ℝ) < a) hc.1.le
  have hlogc : 0 < Real.log c := Real.log_pos hc_gt1
  have hlog_le : Real.log c ≤ Real.log b := Real.log_le_log (by linarith) hc.2.le
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact mul_le_mul hc.2.le hlog_le hlogc.le (by linarith)

/-- Exact Abel summation for prime reciprocals on `(A, B]`. -/
private lemma sum_prime_inv_Ioc_abel {A B : ℕ} (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      chebyshevTheta B * invMulLog B - chebyshevTheta A * invMulLog A +
        ∑ n ∈ Finset.Ico A B, chebyshevTheta n * (invMulLog n - invMulLog (n + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIoc : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot_Ioc : m + 1 ∉ Finset.Ioc A m := by simp
    have hIco : Finset.Ico A (m + 1) = insert m (Finset.Ico A m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot_Ico : m ∉ Finset.Ico A m := by simp
    have htheta_succ : chebyshevTheta (m + 1) =
        chebyshevTheta m + if (m + 1).Prime then Real.log ((m + 1 : ℕ) : ℝ) else 0 := by
      unfold chebyshevTheta
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnot_r : m + 1 ∉ (Finset.range (m + 1)).filter Nat.Prime := by simp
      split_ifs with hp
      · rw [Finset.sum_insert hnot_r, add_comm]
      · simp
    have hfilt : (Finset.Ioc A (m + 1)).filter Nat.Prime =
        if (m + 1).Prime then insert (m + 1) ((Finset.Ioc A m).filter Nat.Prime)
        else (Finset.Ioc A m).filter Nat.Prime := by
      rw [hIoc, Finset.filter_insert]
    rw [hfilt, hIco, Finset.sum_insert hnot_Ico, htheta_succ]
    split_ifs with hp
    · have hnot_f : m + 1 ∉ (Finset.Ioc A m).filter Nat.Prime := fun h =>
        hnot_Ioc (Finset.mem_filter.mp h).1
      rw [Finset.sum_insert hnot_f, ih]
      have hlog_ne : Real.log ((m + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hterm : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) = Real.log ((m + 1 : ℕ) : ℝ) * invMulLog (m + 1) := by
        unfold invMulLog
        field_simp [hlog_ne, hm1_ne]
      rw [hterm]
      ring
    · rw [ih]
      ring

private lemma abel_nat_identity (φ : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    (B : ℝ) * φ B + ∑ n ∈ Finset.Ico A B, (n : ℝ) * (φ n - φ (n + 1)) =
      (A : ℝ) * φ A + ∑ n ∈ Finset.Ioc A B, φ n := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIco : Finset.Ico A (m + 1) = insert m (Finset.Ico A m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot_Ico : m ∉ Finset.Ico A m := by simp
    have hIoc : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot_Ioc : m + 1 ∉ Finset.Ioc A m := by simp
    rw [hIco, Finset.sum_insert hnot_Ico, hIoc, Finset.sum_insert hnot_Ioc, Nat.cast_add, Nat.cast_one]
    linarith

private lemma sum_invMulLog_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, invMulLog n ≤ Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
  have htele : ∑ n ∈ Finset.Ioc A B,
      (Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))) =
      Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) := by
    induction B, hAB using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIoc : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot_Ioc : m + 1 ∉ Finset.Ioc A m := by simp
      rw [hIoc, Finset.sum_insert hnot_Ioc, ih, Nat.add_sub_cancel]
      ring
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  rw [Real.log_div hlogB_pos.ne' hlogA_pos.ne', ← htele]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn3 : 3 ≤ n := by
    have := (Finset.mem_Ioc.mp hn).1
    omega
  exact invMulLog_le_log_log_sub hn3

/-- **Elementary Chebyshev–Mertens interval bound:**
For all `2 ≤ A ≤ B`,
`∑_{A < p ≤ B, p prime} 1 / p ≤ log 4 * (1 / log A + log (log B / log A))`. -/
theorem sum_prime_inv_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log 4 * (1 / Real.log (A : ℝ) + Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))) := by
  rw [sum_prime_inv_Ioc_abel hAB]
  have hB : 2 ≤ B := hA.trans hAB
  have hA_term_nn : 0 ≤ chebyshevTheta A * invMulLog A :=
    mul_nonneg (chebyshevTheta_nonneg A) (invMulLog_pos hA).le
  have hstep1 :
      chebyshevTheta B * invMulLog B - chebyshevTheta A * invMulLog A +
        ∑ n ∈ Finset.Ico A B, chebyshevTheta n * (invMulLog n - invMulLog (n + 1)) ≤
      ((B : ℝ) * Real.log 4) * invMulLog B +
        ∑ n ∈ Finset.Ico A B, ((n : ℝ) * Real.log 4) * (invMulLog n - invMulLog (n + 1)) := by
    have hB_le : chebyshevTheta B * invMulLog B ≤ ((B : ℝ) * Real.log 4) * invMulLog B :=
      mul_le_mul_of_nonneg_right (chebyshevTheta_le B) (invMulLog_pos hB).le
    have hsum_le :
        ∑ n ∈ Finset.Ico A B, chebyshevTheta n * (invMulLog n - invMulLog (n + 1)) ≤
        ∑ n ∈ Finset.Ico A B, ((n : ℝ) * Real.log 4) * (invMulLog n - invMulLog (n + 1)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn2 : 2 ≤ n := hA.trans (Finset.mem_Ico.mp hn).1
      exact mul_le_mul_of_nonneg_right (chebyshevTheta_le n)
        (sub_nonneg.mpr (invMulLog_anti hn2))
    linarith
  have hfactor :
      ((B : ℝ) * Real.log 4) * invMulLog B +
        ∑ n ∈ Finset.Ico A B, ((n : ℝ) * Real.log 4) * (invMulLog n - invMulLog (n + 1)) =
      Real.log 4 * ((B : ℝ) * invMulLog B +
        ∑ n ∈ Finset.Ico A B, (n : ℝ) * (invMulLog n - invMulLog (n + 1))) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun n _ => by ring
  have hA_ne : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
  have hA_simp : (A : ℝ) * invMulLog A = 1 / Real.log (A : ℝ) := by
    unfold invMulLog
    field_simp [hA_ne]
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    chebyshevTheta B * invMulLog B - chebyshevTheta A * invMulLog A +
        ∑ n ∈ Finset.Ico A B, chebyshevTheta n * (invMulLog n - invMulLog (n + 1))
      ≤ Real.log 4 * ((B : ℝ) * invMulLog B +
          ∑ n ∈ Finset.Ico A B, (n : ℝ) * (invMulLog n - invMulLog (n + 1))) :=
        hfactor ▸ hstep1
    _ = Real.log 4 * (1 / Real.log (A : ℝ) + ∑ n ∈ Finset.Ioc A B, invMulLog n) := by
        rw [abel_nat_identity invMulLog hAB, hA_simp]
    _ ≤ Real.log 4 * (1 / Real.log (A : ℝ) + Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_invMulLog_Ioc_le hA hAB)) hlog4_nn

/-- Full prime-reciprocal upper bound up to `N ≥ 2`:
`∑_{p ≤ N} 1 / p ≤ 1/2 + log 4 * (1 / log 2 + log (log N / log 2))`. -/
theorem sum_prime_inv_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      1 / 2 + Real.log 4 * (1 / Real.log 2 + Real.log (Real.log (N : ℝ) / Real.log 2)) := by
  have hsplit : (Finset.Icc 1 N).filter Nat.Prime =
      insert 2 ((Finset.Ioc 2 N).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hpN⟩, hpp⟩
      by_cases hp2 : p = 2
      · left; exact hp2
      · right
        have := hpp.two_le
        exact ⟨⟨by omega, hpN⟩, hpp⟩
    · rintro (rfl | ⟨⟨hp2, hpN⟩, hpp⟩)
      · exact ⟨⟨by omega, hN⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpN⟩, hpp⟩
  have hnot2 : 2 ∉ (Finset.Ioc 2 N).filter Nat.Prime := by simp
  rw [hsplit, Finset.sum_insert hnot2]
  have h := sum_prime_inv_Ioc_le (A := 2) (B := N) le_rfl hN
  norm_num at h ⊢
  linarith

/-- Asymptotic Mertens upper bound: `∑_{p ≤ X} 1 / p ≤ C * log (log X)` eventually as `X → ∞`. -/
theorem sum_prime_inv_le_const_mul_log_log :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        C * Real.log (Real.log X) := by
  let C₀ : ℝ := 1 / 2 + Real.log 4 * (1 / Real.log 2 - Real.log (Real.log 2))
  let C : ℝ := max 1 (|C₀| + Real.log 4)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT_top : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), hT_top.eventually (eventually_ge_atTop (1 : ℝ))] with
    X hX4 hT1
  have hfl2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hfl_pos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊X⌋₊)
  have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hlogfl_pos : 0 < Real.log (⌊X⌋₊ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊X⌋₊))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog_le : Real.log (Real.log (⌊X⌋₊ : ℝ)) ≤ Real.log (Real.log X) :=
    Real.log_le_log hlogfl_pos (Real.log_le_log hfl_pos hfl_le)
  have h1 := sum_prime_inv_le hfl2
  rw [Real.log_div hlogfl_pos.ne' hlog2_pos.ne'] at h1
  have h2 :
      1 / 2 + Real.log 4 * (1 / Real.log 2 + (Real.log (Real.log (⌊X⌋₊ : ℝ)) - Real.log (Real.log 2))) =
      C₀ + Real.log 4 * Real.log (Real.log (⌊X⌋₊ : ℝ)) := by
    dsimp only [C₀]; ring
  rw [h2] at h1
  have h3 : C₀ ≤ |C₀| * Real.log (Real.log X) := by
    calc C₀ ≤ |C₀| := le_abs_self C₀
      _ = |C₀| * 1 := (mul_one _).symm
      _ ≤ |C₀| * Real.log (Real.log X) := mul_le_mul_of_nonneg_left hT1 (abs_nonneg _)
  have h4 : Real.log 4 * Real.log (Real.log (⌊X⌋₊ : ℝ)) ≤ Real.log 4 * Real.log (Real.log X) :=
    mul_le_mul_of_nonneg_left hlog_le hlog4_nn
  have h5 : (|C₀| + Real.log 4) * Real.log (Real.log X) ≤ C * Real.log (Real.log X) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  linarith

/-- Extreme-primes reciprocal bound (`abelian.tex` `#L209-L210`):
`∑_{p ≤ X, p < T ∨ p > X^{1/T}} 1 / p = O(1 + log T)` for `T = log (log X)`. -/
theorem sum_prime_inv_extreme_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let T := Real.log (Real.log X)
      ∑ p ∈ ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter
          (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
        C * (1 + Real.log T) := by
  let C₀ : ℝ := 1 / 2 + Real.log 4 * (1 / Real.log 2 - Real.log (Real.log 2))
  let C : ℝ := max 1 (|C₀| + 4 * Real.log 4)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT_top : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hratio_top : Tendsto (fun X : ℝ => Real.log X / Real.log (Real.log X)) atTop atTop := by
    have h1 : Tendsto (fun u : ℝ => u / Real.log u) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨max 4 (((max M 1) * 2) ^ 2), fun u hu => ?_⟩
      have hu4 : 4 ≤ u := (le_max_left _ _).trans hu
      have hu_pos : 0 < u := by linarith
      have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
      have hsq : Real.log u ≤ 2 * Real.sqrt u := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
        have hlog_sq : Real.log (Real.sqrt u) = Real.log u / 2 := by
          rw [Real.log_sqrt hu_pos.le]
        linarith
      have hMsq : (max M 1) * 2 ≤ Real.sqrt u := by
        have h2 : ((max M 1) * 2) ^ 2 ≤ u := (le_max_right _ _).trans hu
        calc (max M 1) * 2 = Real.sqrt (((max M 1) * 2) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt u := Real.sqrt_le_sqrt h2
      rw [le_div_iff₀ hlogu_pos]
      have hmul : M * Real.log u ≤ (max M 1) * (2 * Real.sqrt u) := by
        have hM1 : M ≤ max M 1 := le_max_left _ _
        have hM1_nn : 0 ≤ max M 1 := by positivity
        calc M * Real.log u ≤ (max M 1) * Real.log u :=
              mul_le_mul_of_nonneg_right hM1 hlogu_pos.le
          _ ≤ (max M 1) * (2 * Real.sqrt u) := mul_le_mul_of_nonneg_left hsq hM1_nn
      have hu_eq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      nlinarith [Real.sqrt_nonneg u]
    exact h1.comp Real.tendsto_log_atTop
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 4)),
    hT_top.eventually (eventually_ge_atTop (4 : ℝ)),
    hratio_top.eventually (eventually_ge_atTop (4 : ℝ))] with X hX_big hT4 hrat4
  intro T
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hlogX_pos : 0 < Real.log X := by
    have h := Real.log_le_log (Real.exp_pos _) hX_big
    rw [Real.log_exp] at h
    linarith [Real.exp_pos 4]
  have hT_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have h : Real.exp 1 ≤ T := by
      have : Real.exp 1 ≤ 4 := by
        have := Real.exp_one_lt_d9
        linarith
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h
    rwa [Real.log_exp] at h2
  -- Split into `p < T` (bounded by `Icc 1 ⌊T⌋₊`) and `X^{1/T} < p ≤ X` (bounded by `Ioc ⌊X^{1/T}⌋₊ ⌊X⌋₊`).
  let A : ℕ := ⌊X ^ (1 / T)⌋₊
  let B : ℕ := ⌊X⌋₊
  let S_lo : Finset ℕ := (Finset.Icc 1 ⌊T⌋₊).filter Nat.Prime
  let S_hi : Finset ℕ := (Finset.Ioc A B).filter Nat.Prime
  have hsub : ((Finset.Icc 1 B).filter Nat.Prime).filter
      (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)) ⊆ S_lo ∪ S_hi := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, S_lo, S_hi, Finset.mem_Ioc] at hp ⊢
    obtain ⟨⟨⟨hp1, hpB⟩, hpp⟩, hlt | hgt⟩ := hp
    · left
      exact ⟨⟨hp1, Nat.le_floor hlt.le⟩, hpp⟩
    · right
      have hA_lt : A < p := (Nat.floor_lt' (by omega)).mpr hgt
      exact ⟨⟨hA_lt, hpB⟩, hpp⟩
  have hsum_split :
      ∑ p ∈ ((Finset.Icc 1 B).filter Nat.Prime).filter
          (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
        (∑ p ∈ S_lo, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ S_hi, (1 : ℝ) / (p : ℝ)) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hsub
      (fun _ _ _ => by positivity)
    have hui := Finset.sum_union_inter (s₁ := S_lo) (s₂ := S_hi) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    have hinter : 0 ≤ ∑ p ∈ S_lo ∩ S_hi, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  -- Bound `S_lo`: `≤ C₀ + log 4 * log (log T) ≤ |C₀| + log 4 * log T`.
  have hflT2 : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hlo_bd : ∑ p ∈ S_lo, (1 : ℝ) / (p : ℝ) ≤ |C₀| + Real.log 4 * Real.log T := by
    have h1 := sum_prime_inv_le hflT2
    have hflT_pos : (0 : ℝ) < (⌊T⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊T⌋₊)
    have hflT_le : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT_pos.le
    have hlogflT_pos : 0 < Real.log (⌊T⌋₊ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊T⌋₊))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    rw [Real.log_div hlogflT_pos.ne' hlog2_pos.ne'] at h1
    have h2 :
        1 / 2 + Real.log 4 * (1 / Real.log 2 + (Real.log (Real.log (⌊T⌋₊ : ℝ)) - Real.log (Real.log 2))) =
        C₀ + Real.log 4 * Real.log (Real.log (⌊T⌋₊ : ℝ)) := by
      dsimp only [C₀]; ring
    rw [h2] at h1
    have hloglog_le : Real.log (Real.log (⌊T⌋₊ : ℝ)) ≤ Real.log T := by
      have ha : Real.log (⌊T⌋₊ : ℝ) ≤ Real.log T := Real.log_le_log hflT_pos hflT_le
      have hb : Real.log (Real.log T) ≤ Real.log T := by
        have h := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hlogT_ge1)
        linarith
      exact (Real.log_le_log hlogflT_pos ha).trans hb
    have hC0 : C₀ ≤ |C₀| := le_abs_self C₀
    have hmul : Real.log 4 * Real.log (Real.log (⌊T⌋₊ : ℝ)) ≤ Real.log 4 * Real.log T :=
      mul_le_mul_of_nonneg_left hloglog_le hlog4_nn
    linarith
  -- Bound `S_hi`: `log A ≥ (1/2) * (log X / T) ≥ 2`, `log B ≤ log X`, so `log B / log A ≤ 2 * T`.
  have hX1T_ge : Real.exp 4 ≤ X ^ (1 / T) := by
    rw [Real.rpow_def_of_pos hX_pos]
    apply Real.exp_le_exp.mpr
    have : 4 ≤ Real.log X / T := hrat4
    linarith [show Real.log X * (1 / T) = Real.log X / T by ring]
  have hA_ge4 : 4 ≤ A := by
    refine Nat.le_floor ?_
    have : (4 : ℝ) ≤ Real.exp 4 := by
      have h := Real.add_one_le_exp (4 : ℝ); linarith
    exact this.trans hX1T_ge
  have hA_le_B : A ≤ B := by
    refine Nat.floor_mono ?_
    calc X ^ (1 / T) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ Real.exp 4)])
            (by rw [div_le_one hT_pos]; linarith)
      _ = X := Real.rpow_one X
  have hhi_bd : ∑ p ∈ S_hi, (1 : ℝ) / (p : ℝ) ≤ Real.log 4 * (2 + Real.log T) := by
    have h1 := sum_prime_inv_Ioc_le (A := A) (B := B) (by omega) hA_le_B
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hA_gt_half : (1 / 2) * X ^ (1 / T) ≤ (A : ℝ) := by
      have hlt : X ^ (1 / T) - 1 < (A : ℝ) := Nat.sub_one_lt_floor _
      have h2le : (2 : ℝ) ≤ X ^ (1 / T) := by
        have h := Real.add_one_le_exp (4 : ℝ); linarith
      linarith
    have hlogA_lo : Real.log X / (2 * T) ≤ Real.log (A : ℝ) := by
      have hstep : Real.log ((1 / 2) * X ^ (1 / T)) ≤ Real.log (A : ℝ) :=
        Real.log_le_log (by positivity) hA_gt_half
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX_pos _).ne',
          Real.log_rpow hX_pos] at hstep
      have hloghalf : -1 ≤ Real.log (1 / 2 : ℝ) := by
        rw [one_div, Real.log_inv]
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9; linarith
        linarith
      have hrat2 : 2 ≤ Real.log X / (2 * T) := by
        have : 4 ≤ Real.log X / T := hrat4
        linarith [show Real.log X / (2 * T) = (Real.log X / T) / 2 by ring]
      linarith [show 1 / T * Real.log X = Real.log X / T by ring,
                show Real.log X / T - Real.log X / (2 * T) = Real.log X / (2 * T) by ring]
    have hlogA_ge2 : 2 ≤ Real.log (A : ℝ) := by
      have : 4 ≤ Real.log X / T := hrat4
      linarith [show Real.log X / (2 * T) = (Real.log X / T) / 2 by ring]
    have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hlogB_le : Real.log (B : ℝ) ≤ Real.log X :=
      Real.log_le_log hB_pos (Nat.floor_le hX_pos.le)
    have hquot_le : Real.log (B : ℝ) / Real.log (A : ℝ) ≤ 2 * T := by
      rw [div_le_iff₀ hlogA_pos]
      calc Real.log (B : ℝ) ≤ Real.log X := hlogB_le
        _ = (2 * T) * (Real.log X / (2 * T)) := by field_simp [hT_pos.ne']
        _ ≤ (2 * T) * Real.log (A : ℝ) := mul_le_mul_of_nonneg_left hlogA_lo (by positivity)
    have hlogB_pos : 0 < Real.log (B : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    have hlog_quot : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤ Real.log 2 + Real.log T := by
      calc Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))
          ≤ Real.log (2 * T) := Real.log_le_log (div_pos hlogB_pos hlogA_pos) hquot_le
        _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) hT_pos.ne'
    have hinv_le : 1 / Real.log (A : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hlogA_ge2
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hlog4_nn)
    linarith
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC_ge : |C₀| + 4 * Real.log 4 ≤ C := le_max_right _ _
  have h1T_pos : 0 ≤ 1 + Real.log T := by linarith
  calc
    ∑ p ∈ ((Finset.Icc 1 B).filter Nat.Prime).filter
        (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)), (1 : ℝ) / (p : ℝ)
      ≤ |C₀| + Real.log 4 * Real.log T + Real.log 4 * (2 + Real.log T) := by linarith
    _ ≤ (|C₀| + 4 * Real.log 4) * (1 + Real.log T) := by nlinarith [abs_nonneg C₀]
    _ ≤ C * (1 + Real.log T) := mul_le_mul_of_nonneg_right hC_ge h1T_pos

/-- Elementary short-interval reciprocal bound: for `0 < a` and `b ≤ (1 + ρ) * a`,
`∑_{a < p ≤ b, p prime} 1 / p ≤ ρ + 1 / a`. -/
theorem sum_prime_inv_short_interval_le {a b ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ)
    (hb : b ≤ (1 + ρ) * a) :
    ∑ p ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun (p : ℕ) => p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b),
      (1 : ℝ) / (p : ℝ) ≤ ρ + 1 / a := by
  by_cases hb0 : b < 0
  · have hfl0 : ⌊b⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    simp only [hfl0, Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.filter_empty, Finset.sum_empty]
    positivity
  push Not at hb0
  let S : Finset ℕ :=
    (Finset.Icc 1 ⌊b⌋₊).filter (fun (p : ℕ) => p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b)
  have hsub : S ⊆ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    exact ⟨(Nat.floor_lt' (by omega)).mpr hp.2.2.1, hp.1.2⟩
  have hcard : (S.card : ℝ) ≤ ρ * a + 1 := by
    have hc1 : S.card ≤ ⌊b⌋₊ - ⌊a⌋₊ := by
      calc S.card ≤ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).card := Finset.card_le_card hsub
        _ = ⌊b⌋₊ - ⌊a⌋₊ := Nat.card_Ioc ⌊a⌋₊ ⌊b⌋₊
    by_cases hab : ⌊a⌋₊ ≤ ⌊b⌋₊
    · have hcast : ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) = (⌊b⌋₊ : ℝ) - (⌊a⌋₊ : ℝ) := Nat.cast_sub hab
      have h1 : (S.card : ℝ) ≤ (⌊b⌋₊ : ℝ) - (⌊a⌋₊ : ℝ) := hcast ▸ Nat.cast_le.mpr hc1
      have h2 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb0
      have h3 : a - 1 < (⌊a⌋₊ : ℝ) := Nat.sub_one_lt_floor a
      nlinarith
    · have h0 : ⌊b⌋₊ - ⌊a⌋₊ = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hab)
      rw [h0] at hc1
      have hS0 : S.card = 0 := Nat.eq_zero_of_le_zero hc1
      rw [hS0, Nat.cast_zero]
      nlinarith
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ S, (1 : ℝ) / a := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpa : a < (p : ℝ) := (Finset.mem_filter.mp hp).2.2.1
        exact one_div_le_one_div_of_le ha hpa.le
    _ = (S.card : ℝ) * (1 / a) := by simp
    _ ≤ (ρ * a + 1) * (1 / a) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ρ + 1 / a := by field_simp [ha.ne']

end Mertens

/-! ## 2. Weighted expectation, event probabilities, and Markov's inequality -/

section WeightedLaw

variable (G : Type*) [Group G] [Fintype G]

/-- Weighted expectation under the squarefree conductor law on `[1, X]`. -/
def weightedExp (S : PrimeSet) (X : ℝ) (f : ℕ → ℝ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, conductorWeight G S m * f m) / D_sum G S X

/-- Weighted probability of an event `P : ℕ → Prop` on `[1, X]`. -/
def eventProb (S : PrimeSet) (X : ℝ) (P : ℕ → Prop) : ℝ :=
  (∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, conductorWeight G S m) / D_sum G S X

lemma eventProb_nonneg (S : PrimeSet) (X : ℝ) (P : ℕ → Prop) :
    0 ≤ eventProb G S X P :=
  div_nonneg (Finset.sum_nonneg fun m _ => conductorWeight_nonneg G S m) (D_sum_nonneg G S X)

lemma eventProb_div_eq_divProb (S : PrimeSet) (X : ℝ) (r : ℕ) :
    eventProb G S X (fun m => r ∣ m) = divProb G S X r := by
  unfold eventProb divProb D_div_sum
  congr 1
  exact Finset.sum_congr (by ext m; simp) fun _ _ => rfl

lemma eventProb_mono (S : PrimeSet) (X : ℝ) {P Q : ℕ → Prop} (hPQ : ∀ m, P m → Q m) :
    eventProb G S X P ≤ eventProb G S X Q := by
  unfold eventProb
  refine div_le_div_of_nonneg_right ?_ (D_sum_nonneg G S X)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => conductorWeight_nonneg G S m)
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, hPQ m hm.2⟩

/-- Markov's inequality for the weighted conductor law. -/
theorem eventProb_markov (S : PrimeSet) (X : ℝ) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m)
    {t : ℝ} (ht : 0 < t) :
    eventProb G S X (fun m => t ≤ f m) ≤ weightedExp G S X f / t := by
  unfold eventProb weightedExp
  rw [div_div, mul_comm (D_sum G S X) t, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (D_sum_nonneg G S X)
  rw [le_div_iff₀ ht, Finset.sum_mul]
  calc ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m => t ≤ f m), conductorWeight G S m * t
      ≤ ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m => t ≤ f m), conductorWeight G S m * f m := by
        refine Finset.sum_le_sum fun m hm => ?_
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hm).2 (conductorWeight_nonneg G S m)
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, conductorWeight G S m * f m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ =>
          mul_nonneg (conductorWeight_nonneg G S m) (hf m)

/-- Exact linearity of expectation for a sum of prime-divisibility indicators. -/
theorem weightedExp_sum_prime_indicator (S : PrimeSet) (X : ℝ) (P : Finset ℕ) :
    weightedExp G S X (fun m => ((m.primeFactors ∩ P).card : ℝ)) =
      ∑ p ∈ P.filter Nat.Prime, divProb G S X p := by
  unfold weightedExp divProb D_div_sum
  rw [← Finset.sum_div]
  congr 1
  have hinner : ∀ m ∈ Finset.Icc 1 ⌊X⌋₊,
      conductorWeight G S m * ((m.primeFactors ∩ P).card : ℝ) =
        ∑ p ∈ P.filter Nat.Prime, if p ∣ m then conductorWeight G S m else 0 := by
    intro m hm
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1; omega
    have heq : m.primeFactors ∩ P = (P.filter Nat.Prime).filter (fun p => p ∣ m) := by
      ext p
      simp only [Finset.mem_inter, Nat.mem_primeFactors, Finset.mem_filter]
      exact ⟨fun ⟨⟨hpp, hpm, _⟩, hpP⟩ => ⟨⟨hpP, hpp⟩, hpm⟩,
             fun ⟨⟨hpP, hpp⟩, hpm⟩ => ⟨⟨hpp, hpm, hm0⟩, hpP⟩⟩
    rw [heq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_filter]

/-- Exact formula `E[ω(m)] = ∑_{p ≤ X} divProb G S X p`. -/
theorem weightedExp_omega_eq_sum_divProb (S : PrimeSet) (X : ℝ) :
    weightedExp G S X (fun m => (m.primeFactors.card : ℝ)) =
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, divProb G S X p := by
  rw [← weightedExp_sum_prime_indicator G S X (Finset.Icc 1 ⌊X⌋₊)]
  unfold weightedExp
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_eq : m.primeFactors ∩ Finset.Icc 1 ⌊X⌋₊ = m.primeFactors := by
    refine Finset.inter_eq_left.mpr fun p hp => ?_
    have h1 := (Finset.mem_Icc.mp hm).1
    have h2 := (Finset.mem_Icc.mp hm).2
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_Icc.mpr ⟨hpp.pos, (Nat.le_of_dvd (by omega) hpd).trans h2⟩
  dsimp only
  rw [hm_eq]

end WeightedLaw

/-! ## 3. Prime-factor count cut `ω(m) ≤ T²` and extreme-prime expectation -/

section OmegaAndExtremes

variable (G : Type*) [Group G] [Fintype G] [Nontrivial G]

/-- `E[ω(m)] = O_{G,S}(log log X)`. -/
theorem weightedExp_omega_le_const_mul_log_log (S : PrimeSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      weightedExp G S X (fun m => (m.primeFactors.card : ℝ)) ≤ C * Real.log (Real.log X) := by
  obtain ⟨C₁, hC₁, hdiv⟩ := divProb_prime_le_const_mul G S
  obtain ⟨C₂, hC₂, hmert⟩ := sum_prime_inv_le_const_mul_log_log
  let C : ℝ := C₁ * (Fintype.card G : ℝ) * C₂
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hdiv, hmert] with X hX_div hX_mert
  rw [weightedExp_omega_eq_sum_divProb G S X]
  have hterm : ∀ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      divProb G S X p ≤ C₁ * (Fintype.card G : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have h1 := hX_div ⟨p, hpp⟩
    have hw : (localWeight G S ⟨p, hpp⟩ : ℝ) ≤ (Fintype.card G : ℝ) := by
      have : localWeight G S ⟨p, hpp⟩ ≤ Fintype.card G :=
        (localWeight_le_card_sub_one G S ⟨p, hpp⟩).trans (Nat.sub_le _ _)
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    calc divProb G S X p
        ≤ C₁ * ((localWeight G S ⟨p, hpp⟩ : ℝ) / (p : ℝ)) := h1
      _ ≤ C₁ * ((Fintype.card G : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw hp_pos.le) hC₁.le
      _ = C₁ * (Fintype.card G : ℝ) * ((1 : ℝ) / (p : ℝ)) := by ring
  calc ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, divProb G S X p
      ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          C₁ * (Fintype.card G : ℝ) * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
    _ = C₁ * (Fintype.card G : ℝ) *
          ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C₁ * (Fintype.card G : ℝ) * (C₂ * Real.log (Real.log X)) :=
        mul_le_mul_of_nonneg_left hX_mert (by positivity)
    _ = C * Real.log (Real.log X) := by dsimp only [C]; ring

/-- **`abelian.tex` `#L212` (`ω(m) ≤ T²` cut):**
`P(ω(m) > (log log X)²) → 0` as `X → ∞`. -/
theorem eventProb_omega_gt_T_sq_tendsto_zero (S : PrimeSet) :
    Tendsto (fun X : ℝ =>
      eventProb G S X (fun m => (Real.log (Real.log X)) ^ 2 < (m.primeFactors.card : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hExp⟩ := weightedExp_omega_le_const_mul_log_log G S
  have hT_top : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hC_div_T : Tendsto (fun X : ℝ => C / Real.log (Real.log X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hT_top
  refine squeeze_zero' (Eventually.of_forall fun X => eventProb_nonneg G S X _) ?_ hC_div_T
  filter_upwards [hExp, hT_top.eventually (eventually_gt_atTop (0 : ℝ))] with X hX_exp hT_pos
  have hT2_pos : 0 < (Real.log (Real.log X)) ^ 2 := pow_pos hT_pos 2
  have hmono := eventProb_mono G S X
    (P := fun m => (Real.log (Real.log X)) ^ 2 < (m.primeFactors.card : ℝ))
    (Q := fun m => (Real.log (Real.log X)) ^ 2 ≤ (m.primeFactors.card : ℝ))
    (fun _ h => h.le)
  have hmark := eventProb_markov G S X (f := fun m => (m.primeFactors.card : ℝ))
    (fun _ => Nat.cast_nonneg _) hT2_pos
  calc eventProb G S X (fun m => (Real.log (Real.log X)) ^ 2 < (m.primeFactors.card : ℝ))
      ≤ weightedExp G S X (fun m => (m.primeFactors.card : ℝ)) / (Real.log (Real.log X)) ^ 2 :=
        hmono.trans hmark
    _ ≤ (C * Real.log (Real.log X)) / (Real.log (Real.log X)) ^ 2 :=
        div_le_div_of_nonneg_right hX_exp hT2_pos.le
    _ = C / Real.log (Real.log X) := by
        field_simp [hT_pos.ne']

/-- **`abelian.tex` `#L209-L210` (extreme primes outside `[T, X^{1/T}]`):**
The expected number of prime divisors of `m` outside `[T, X^{1/T}]` is `O_{G,S}(1 + log T)`. -/
theorem weightedExp_extreme_primes_le (S : PrimeSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let T := Real.log (Real.log X)
      weightedExp G S X (fun m =>
        ((m.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ))).card : ℝ)) ≤
        C * (1 + Real.log T) := by
  obtain ⟨C₁, hC₁, hdiv⟩ := divProb_prime_le_const_mul G S
  obtain ⟨C₂, hC₂, hext⟩ := sum_prime_inv_extreme_le
  let C : ℝ := C₁ * (Fintype.card G : ℝ) * C₂
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hdiv, hext] with X hX_div hX_ext
  intro T
  let P : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ))
  have hEq :
      weightedExp G S X (fun m =>
        ((m.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ))).card : ℝ)) =
      weightedExp G S X (fun m => ((m.primeFactors ∩ P).card : ℝ)) := by
    unfold weightedExp
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have h1 := (Finset.mem_Icc.mp hm).1
    have h2 := (Finset.mem_Icc.mp hm).2
    have hset : m.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)) =
        m.primeFactors ∩ P := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter, P, Finset.mem_Icc]
      constructor
      · rintro ⟨hp, hor⟩
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        exact ⟨hp, ⟨hpp.pos, (Nat.le_of_dvd (by omega) hpd).trans h2⟩, hor⟩
      · rintro ⟨hp, _, hor⟩
        exact ⟨hp, hor⟩
    dsimp only
    rw [hset]
  rw [hEq, weightedExp_sum_prime_indicator G S X P]
  have hP_filt : P.filter Nat.Prime =
      ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter
        (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)) := by
    ext p; simp only [P, Finset.mem_filter]; tauto
  rw [hP_filt]
  have hterm : ∀ p ∈ ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter
      (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)),
      divProb G S X p ≤ C₁ * (Fintype.card G : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h1 := hX_div ⟨p, hpp⟩
    have hw : (localWeight G S ⟨p, hpp⟩ : ℝ) ≤ (Fintype.card G : ℝ) := by
      have : localWeight G S ⟨p, hpp⟩ ≤ Fintype.card G :=
        (localWeight_le_card_sub_one G S ⟨p, hpp⟩).trans (Nat.sub_le _ _)
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    calc divProb G S X p
        ≤ C₁ * ((localWeight G S ⟨p, hpp⟩ : ℝ) / (p : ℝ)) := h1
      _ ≤ C₁ * ((Fintype.card G : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw hp_pos.le) hC₁.le
      _ = C₁ * (Fintype.card G : ℝ) * ((1 : ℝ) / (p : ℝ)) := by ring
  calc ∑ p ∈ ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter
          (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)), divProb G S X p
      ≤ ∑ p ∈ ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter
          (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)),
          C₁ * (Fintype.card G : ℝ) * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
    _ = C₁ * (Fintype.card G : ℝ) *
          ∑ p ∈ ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter
            (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C₁ * (Fintype.card G : ℝ) * (C₂ * (1 + Real.log T)) :=
        mul_le_mul_of_nonneg_left hX_ext (by positivity)
    _ = C * (1 + Real.log T) := by dsimp only [C]; ring

end OmegaAndExtremes

/-! ## 4. Interval collision cut (`abelian.tex` `#L212-L218`) -/

section Collisions

variable (G : Type*) [Group G] [Fintype G] [Nontrivial G]

/-- Event that `m` has two distinct prime divisors in the same interval `(a i, b i]`
for some `i ∈ I`. -/
def hasIntervalCollision {ι : Type*} (I : Finset ι) (a b : ι → ℝ) (m : ℕ) : Prop :=
  ∃ i ∈ I, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
    a i < (p : ℝ) ∧ (p : ℝ) ≤ b i ∧ a i < (q : ℝ) ∧ (q : ℝ) ≤ b i ∧ p ∣ m ∧ q ∣ m

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) :
    ∑ b ∈ s.biUnion f, w b ≤ ∑ a ∈ s, ∑ b ∈ f a, w b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hxt]
    have hui := Finset.sum_union_inter (s₁ := f x) (s₂ := t.biUnion f) (f := w)
    have hinter : 0 ≤ ∑ b ∈ f x ∩ t.biUnion f, w b := Finset.sum_nonneg fun b _ => hw b
    linarith

/-- **General interval-collision upper bound (`abelian.tex` `#L216-L218`):**
For any finite family `I` of pairwise-disjoint intervals `(a i, b i]` contained in `[H_min, X]`
with endpoint ratio `b i ≤ (1 + ρ) * a i`,
`eventProb G S X (hasIntervalCollision I a b) ≤ C * (ρ + 1 / H_min) * log (log X)`. -/
theorem eventProb_interval_collision_le (S : PrimeSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {ι : Type*} (I : Finset ι) (a b : ι → ℝ) (H_min ρ : ℝ),
        0 < H_min → 0 ≤ ρ →
        (∀ i ∈ I, H_min ≤ a i ∧ b i ≤ (1 + ρ) * a i ∧ b i ≤ X) →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          ∀ p : ℕ, ¬ (a i < (p : ℝ) ∧ (p : ℝ) ≤ b i ∧ a j < (p : ℝ) ∧ (p : ℝ) ≤ b j)) →
        eventProb G S X (hasIntervalCollision I a b) ≤
          C * (ρ + 1 / H_min) * Real.log (Real.log X) := by
  obtain ⟨C₁, hC₁, hdiv2⟩ := divProb_two_primes_le_const_mul G S
  obtain ⟨C₂, hC₂, hmert⟩ := sum_prime_inv_le_const_mul_log_log
  let C : ℝ := C₁ * (Fintype.card G : ℝ) ^ 2 * C₂
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hdiv2, hmert, eventually_gt_atTop (1 : ℝ)] with X hX_div2 hX_mert hX1
  intro ι I a b H_min ρ hH_pos hρ_nn hbounds hdisj
  let P_int : ι → Finset ℕ := fun i =>
    (Finset.Icc 1 ⌊X⌋₊).filter (fun p => p.Prime ∧ a i < (p : ℝ) ∧ (p : ℝ) ≤ b i)
  -- Union bound over `i ∈ I` and ordered pairs `(p, q) ∈ P_int i ×ˢ P_int i` with `p ≠ q`.
  let pairs : ι → Finset (ℕ × ℕ) := fun i =>
    (P_int i ×ˢ P_int i).filter (fun pq => pq.1 ≠ pq.2)
  have hsub :
      (Finset.Icc 1 ⌊X⌋₊).filter (hasIntervalCollision I a b) ⊆
        I.biUnion (fun i => (pairs i).biUnion
          (fun pq => (Finset.Icc 1 ⌊X⌋₊).filter (fun m => pq.1 * pq.2 ∣ m))) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_biUnion, hasIntervalCollision] at hm ⊢
    obtain ⟨hmIcc, i, hiI, p, q, hpp, hqp, hne, hap, hpb, haq, hqb, hpm, hqm⟩ := hm
    have h1 := (Finset.mem_Icc.mp hmIcc).1
    have h2 := (Finset.mem_Icc.mp hmIcc).2
    have hp_mem : p ∈ P_int i := by
      simp only [P_int, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpp.pos, (Nat.le_of_dvd (by omega) hpm).trans h2⟩, hpp, hap, hpb⟩
    have hq_mem : q ∈ P_int i := by
      simp only [P_int, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hqp.pos, (Nat.le_of_dvd (by omega) hqm).trans h2⟩, hqp, haq, hqb⟩
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).mpr hne
    refine ⟨i, hiI, (p, q), ?_, hmIcc, hcop.mul_dvd_of_dvd_of_dvd hpm hqm⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hp_mem, hq_mem⟩, hne⟩
  let w : ℕ → ℝ := conductorWeight G S
  have hw_nn : ∀ m, 0 ≤ w m := conductorWeight_nonneg G S
  let divSet : ℕ × ℕ → Finset ℕ := fun pq =>
    (Finset.Icc 1 ⌊X⌋₊).filter (fun m => pq.1 * pq.2 ∣ m)
  have hprob_le :
      eventProb G S X (hasIntervalCollision I a b) ≤
        ∑ i ∈ I, ∑ pq ∈ pairs i, divProb G S X (pq.1 * pq.2) := by
    unfold eventProb divProb D_div_sum
    simp_rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (D_sum_nonneg G S X)
    change ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (hasIntervalCollision I a b), w m ≤
      ∑ i ∈ I, ∑ pq ∈ pairs i, ∑ m ∈ divSet pq, w m
    calc ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (hasIntervalCollision I a b), w m
        ≤ ∑ m ∈ I.biUnion (fun i => (pairs i).biUnion divSet), w m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw_nn _
      _ ≤ ∑ i ∈ I, ∑ m ∈ (pairs i).biUnion divSet, w m :=
          sum_biUnion_le_of_nonneg I (fun i => (pairs i).biUnion divSet) w hw_nn
      _ ≤ ∑ i ∈ I, ∑ pq ∈ pairs i, ∑ m ∈ divSet pq, w m :=
          Finset.sum_le_sum fun i _ => sum_biUnion_le_of_nonneg (pairs i) divSet w hw_nn
  -- Bound each interval's pair sum by `C₁ * |G|^2 * (∑_{p ∈ P_int i} 1 / p)^2`.
  have hinter_sq : ∀ i ∈ I,
      ∑ pq ∈ pairs i, divProb G S X (pq.1 * pq.2) ≤
        C₁ * (Fintype.card G : ℝ) ^ 2 * (∑ p ∈ P_int i, (1 : ℝ) / (p : ℝ)) ^ 2 := by
    intro i _
    have hterm : ∀ pq ∈ pairs i,
        divProb G S X (pq.1 * pq.2) ≤
          C₁ * (Fintype.card G : ℝ) ^ 2 * (((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ))) := by
      intro pq hpq
      simp only [pairs, P_int, Finset.mem_filter, Finset.mem_product] at hpq
      have hpp : pq.1.Prime := hpq.1.1.2.1
      have hqp : pq.2.Prime := hpq.1.2.2.1
      have hne : (⟨pq.1, hpp⟩ : Nat.Primes) ≠ ⟨pq.2, hqp⟩ :=
        fun h => hpq.2 (congrArg Subtype.val h)
      have h1 := hX_div2 ⟨pq.1, hpp⟩ ⟨pq.2, hqp⟩ hne
      have hw1 : (localWeight G S ⟨pq.1, hpp⟩ : ℝ) ≤ (Fintype.card G : ℝ) := by
        have : localWeight G S ⟨pq.1, hpp⟩ ≤ Fintype.card G :=
          (localWeight_le_card_sub_one G S ⟨pq.1, hpp⟩).trans (Nat.sub_le _ _)
        exact_mod_cast this
      have hw2 : (localWeight G S ⟨pq.2, hqp⟩ : ℝ) ≤ (Fintype.card G : ℝ) := by
        have : localWeight G S ⟨pq.2, hqp⟩ ≤ Fintype.card G :=
          (localWeight_le_card_sub_one G S ⟨pq.2, hqp⟩).trans (Nat.sub_le _ _)
        exact_mod_cast this
      have hden_pos : (0 : ℝ) < ((pq.1 * pq.2 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hpp.pos hqp.pos)
      calc divProb G S X (pq.1 * pq.2)
          ≤ C₁ * (((localWeight G S ⟨pq.1, hpp⟩ : ℝ) * (localWeight G S ⟨pq.2, hqp⟩ : ℝ)) /
              ((pq.1 * pq.2 : ℕ) : ℝ)) := h1
        _ ≤ C₁ * (((Fintype.card G : ℝ) * (Fintype.card G : ℝ)) /
              ((pq.1 * pq.2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right
                (mul_le_mul hw1 hw2 (Nat.cast_nonneg _) hcard_pos.le) hden_pos.le)
              hC₁.le
        _ = C₁ * (Fintype.card G : ℝ) ^ 2 * (((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ))) := by
            rw [Nat.cast_mul]; ring
    calc ∑ pq ∈ pairs i, divProb G S X (pq.1 * pq.2)
        ≤ ∑ pq ∈ pairs i,
            C₁ * (Fintype.card G : ℝ) ^ 2 * (((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ))) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ pq ∈ P_int i ×ˢ P_int i,
            C₁ * (Fintype.card G : ℝ) ^ 2 * (((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = C₁ * (Fintype.card G : ℝ) ^ 2 *
            ∑ pq ∈ P_int i ×ˢ P_int i, ((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = C₁ * (Fintype.card G : ℝ) ^ 2 * (∑ p ∈ P_int i, (1 : ℝ) / (p : ℝ)) ^ 2 := by
          congr 1
          rw [sq, Finset.sum_mul_sum, Finset.sum_product]
  -- Bound each factor `∑_{p ∈ P_int i} 1 / p ≤ ρ + 1 / H_min` and sum the other factor via disjointness.
  have hsingle_le : ∀ i ∈ I, ∑ p ∈ P_int i, (1 : ℝ) / (p : ℝ) ≤ ρ + 1 / H_min := by
    intro i hi
    obtain ⟨hHa, hba, hbX⟩ := hbounds i hi
    have hai_pos : 0 < a i := lt_of_lt_of_le hH_pos hHa
    have hP_sub : P_int i ⊆
        (Finset.Icc 1 ⌊b i⌋₊).filter (fun (p : ℕ) => p.Prime ∧ a i < (p : ℝ) ∧ (p : ℝ) ≤ b i) := by
      intro p hp
      simp only [P_int, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, Nat.le_floor hp.2.2.2⟩, hp.2⟩
    have h1 : ∑ p ∈ P_int i, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊b i⌋₊).filter
            (fun (p : ℕ) => p.Prime ∧ a i < (p : ℝ) ∧ (p : ℝ) ≤ b i),
          (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hP_sub
        fun _ _ _ => by positivity
    have h2 := sum_prime_inv_short_interval_le hai_pos hρ_nn hba
    have h3 : 1 / a i ≤ 1 / H_min := one_div_le_one_div_of_le hH_pos hHa
    linarith
  have hsum_disj :
      ∑ i ∈ I, ∑ p ∈ P_int i, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hpw : Set.PairwiseDisjoint (I : Set ι) P_int := by
      intro i hi j hj hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpi hpj
      simp only [P_int, Finset.mem_filter] at hpi hpj
      exact hdisj i hi j hj hne p ⟨hpi.2.2.1, hpi.2.2.2, hpj.2.2.1, hpj.2.2.2⟩
    rw [← Finset.sum_biUnion hpw]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro p hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    simp only [P_int, Finset.mem_filter] at hpi ⊢
    exact ⟨hpi.1, hpi.2.1⟩
  calc eventProb G S X (hasIntervalCollision I a b)
      ≤ ∑ i ∈ I, ∑ pq ∈ pairs i, divProb G S X (pq.1 * pq.2) := hprob_le
    _ ≤ ∑ i ∈ I, C₁ * (Fintype.card G : ℝ) ^ 2 * (∑ p ∈ P_int i, (1 : ℝ) / (p : ℝ)) ^ 2 :=
        Finset.sum_le_sum hinter_sq
    _ = C₁ * (Fintype.card G : ℝ) ^ 2 * ∑ i ∈ I, (∑ p ∈ P_int i, (1 : ℝ) / (p : ℝ)) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C₁ * (Fintype.card G : ℝ) ^ 2 *
          ∑ i ∈ I, (ρ + 1 / H_min) * ∑ p ∈ P_int i, (1 : ℝ) / (p : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hsingle_le i hi)
          (Finset.sum_nonneg fun _ _ => by positivity)
    _ = C₁ * (Fintype.card G : ℝ) ^ 2 * (ρ + 1 / H_min) *
          ∑ i ∈ I, ∑ p ∈ P_int i, (1 : ℝ) / (p : ℝ) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ C₁ * (Fintype.card G : ℝ) ^ 2 * (ρ + 1 / H_min) * (C₂ * Real.log (Real.log X)) :=
        mul_le_mul_of_nonneg_left (hsum_disj.trans hX_mert) (by positivity)
    _ = C * (ρ + 1 / H_min) * Real.log (Real.log X) := by dsimp only [C]; ring

/-- Concrete geometric interval collision rate (`abelian.tex` `#L217-L218`):
for any `η > 0`, `((log X)⁻² + exp (-(log X)^η)) * log (log X) → 0`. -/
theorem geometric_collision_rate_tendsto_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun X : ℝ =>
      ((Real.log X)⁻¹ ^ 2 + 1 / Real.exp ((Real.log X) ^ η)) * Real.log (Real.log X))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u⁻¹ ^ 2 * Real.log u) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact mul_nonneg (by positivity) (Real.log_nonneg hu)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have hlog : Real.log u ≤ u := by
        have h := Real.log_le_sub_one_of_pos hu_pos; linarith
      calc u⁻¹ ^ 2 * Real.log u ≤ u⁻¹ ^ 2 * u :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = u⁻¹ := by field_simp [hu_pos.ne']
  have h2 : Tendsto (fun u : ℝ => (1 / Real.exp (u ^ η)) * Real.log u) atTop (𝓝 0) := by
    have hpow_top : Tendsto (fun u : ℝ => u ^ η) atTop atTop :=
      tendsto_rpow_atTop hη
    have hbound : Tendsto (fun u : ℝ => (2 / η) / u ^ η) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow_top
    refine squeeze_zero' ?_ ?_ hbound
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact mul_nonneg (by positivity) (Real.log_nonneg hu)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      let y : ℝ := u ^ η
      have hy_pos : 0 < y := Real.rpow_pos_of_pos hu_pos η
      have hlog_eq : Real.log u = Real.log y / η := by
        dsimp only [y]
        rw [Real.log_rpow hu_pos]
        field_simp [hη.ne']
      have hlogy_le : Real.log y ≤ y := by
        have h := Real.log_le_sub_one_of_pos hy_pos; linarith
      have hexp_ge : y ^ 2 / 2 ≤ Real.exp y := by
        have h := Real.sum_le_exp_of_nonneg hy_pos.le 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      calc (1 / Real.exp y) * Real.log u
          = Real.log y / (η * Real.exp y) := by rw [hlog_eq]; ring
        _ ≤ y / (η * (y ^ 2 / 2)) := by
            refine div_le_div₀ hy_pos.le hlogy_le (by positivity) ?_
            exact mul_le_mul_of_nonneg_left hexp_ge hη.le
        _ = (2 / η) / y := by field_simp [hη.ne', hy_pos.ne']
  have hsum : Tendsto (fun u : ℝ => (u⁻¹ ^ 2 + 1 / Real.exp (u ^ η)) * Real.log u)
      atTop (𝓝 (0 + 0)) := by
    refine (h1.add h2).congr fun u => by ring
  rw [add_zero] at hsum
  exact hsum.comp Real.tendsto_log_atTop

end Collisions

/-! ## 5. Endpoint-shift cut (`abelian.tex` `#L219-L220`) -/

section EndpointShift

variable (G : Type*) [Group G] [Fintype G] [Nontrivial G]

/-- General shift continuity for `D_sum`: if `α(X) → 1` with eventually `1 ≤ α(X)`, then
`D_sum G S (X / α X) / D_sum G S X → 1`. -/
theorem D_sum_div_shift_tendsto_one (S : PrimeSet) (α : ℝ → ℝ)
    (hα_ge1 : ∀ᶠ X : ℝ in atTop, 1 ≤ α X)
    (hα_lim : Tendsto α atTop (𝓝 1)) :
    Tendsto (fun X : ℝ => D_sum G S (X / α X) / D_sum G S X) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, X₀, hδ_pos, hX₀_e, hrat⟩ :=
    D_sum_div_ratio_uniform G S (ε := ε / 4) (by linarith)
  have hlogα : Tendsto (fun X : ℝ => Real.log (α X)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hα_lim
    rw [Real.log_one] at h
    exact h
  have hinvα : Tendsto (fun X : ℝ => 1 / α X) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div hα_lim one_ne_zero
    rw [div_one] at h
    exact h
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop X₀).and
      (hα_ge1.and
        ((hlogα.eventually (Iio_mem_nhds hδ_pos)).and
          (hinvα.eventually (Metric.ball_mem_nhds (1 : ℝ) (by linarith : 0 < ε / 2))))))
  refine ⟨X₁, fun X hX => ?_⟩
  obtain ⟨hXX₀, hα1, hlogα_lt, hinv_ball⟩ := hX₁ X hX
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) (hX₀_e.trans hXX₀)
    rwa [Real.log_exp] at h
  have hlogα_le : Real.log (α X) ≤ δ * Real.log X := by
    calc Real.log (α X) ≤ δ := hlogα_lt.le
      _ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * Real.log X := mul_le_mul_of_nonneg_left hlogX_ge1 hδ_pos.le
  have hbd := hrat X hXX₀ (α X) hα1 hlogα_le
  have h1α_le1 : 1 / α X ≤ 1 := by
    rw [div_le_one (lt_of_lt_of_le zero_lt_one hα1)]
    exact hα1
  have hε4 : (ε / 4) / α X ≤ ε / 4 := by
    calc (ε / 4) / α X = (ε / 4) * (1 / α X) := by ring
      _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left h1α_le1 (by linarith)
      _ = ε / 4 := mul_one _
  have hinv_dist : |1 / α X - 1| < ε / 2 := by
    simpa [Real.dist_eq] using Metric.mem_ball.mp hinv_ball
  rw [Real.dist_eq]
  have htri := abs_sub_le (D_sum G S (X / α X) / D_sum G S X) (1 / α X) 1
  linarith

/-- **`abelian.tex` `#L219-L220` (endpoint-shift cut):**
For any `c ≥ 0` and `α(X) = (1 + (log X)⁻²) ^ (c * (log log X)²)`,
`eventProb G S X (fun m => X / α X < (m : ℝ)) → 0` as `X → ∞`. -/
theorem eventProb_endpoint_shift_tendsto_zero (S : PrimeSet) {c : ℝ} (hc : 0 ≤ c) :
    let α : ℝ → ℝ := fun X => (1 + (Real.log X)⁻¹ ^ 2) ^ (c * (Real.log (Real.log X)) ^ 2)
    Tendsto (fun X : ℝ => eventProb G S X (fun m => X / α X < (m : ℝ))) atTop (𝓝 0) := by
  intro α
  -- Show `α(X) → 1` by bounding `0 ≤ log (α X) ≤ c * T^2 / (log X)^2 → 0`.
  have hlogα_zero : Tendsto (fun X : ℝ => Real.log (α X)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun X : ℝ => c * (Real.log (Real.log X)) ^ 2 / (Real.log X) ^ 2)
        atTop (𝓝 0) := by
      -- For `u = log X ≥ 1`, `log u ≤ √u`, so `(log u)^2 / u^2 ≤ 1 / u → 0`.
      have hsub : Tendsto (fun u : ℝ => c * (Real.log u) ^ 2 / u ^ 2) atTop (𝓝 0) := by
        have hlim0 : Tendsto (fun u : ℝ => (4 * c) * u⁻¹) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_const_nhds (x := 4 * c)).mul tendsto_inv_atTop_zero
        refine squeeze_zero' ?_ ?_ hlim0
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u _
          positivity
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
          have hu_pos : 0 < u := by linarith
          have hlogu_nn : 0 ≤ Real.log u := Real.log_nonneg hu
          have hsq : Real.log u ≤ 2 * Real.sqrt u := by
            have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
            rw [Real.log_sqrt hu_pos.le] at h
            linarith
          have hsq2 : (Real.log u) ^ 2 ≤ 4 * u := by
            calc (Real.log u) ^ 2 ≤ (2 * Real.sqrt u) ^ 2 :=
                  pow_le_pow_left₀ hlogu_nn hsq 2
              _ = 4 * (Real.sqrt u) ^ 2 := by ring
              _ = 4 * u := by rw [Real.sq_sqrt hu_pos.le]
          calc c * (Real.log u) ^ 2 / u ^ 2
              ≤ c * (4 * u) / u ^ 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 hc) (by positivity)
            _ = (4 * c) * u⁻¹ := by field_simp [hu_pos.ne']
      exact hsub.comp Real.tendsto_log_atTop
    refine squeeze_zero' ?_ ?_ hbound
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
      have hbase_ge1 : 1 ≤ 1 + (Real.log X)⁻¹ ^ 2 := le_add_of_nonneg_right (by positivity)
      dsimp only [α]
      rw [Real.log_rpow (by linarith)]
      exact mul_nonneg (by positivity) (Real.log_nonneg hbase_ge1)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
      have hlogX_pos : 0 < Real.log X := Real.log_pos hX
      dsimp only [α]
      rw [Real.log_rpow (by positivity)]
      have hlog1 : Real.log (1 + (Real.log X)⁻¹ ^ 2) ≤ (Real.log X)⁻¹ ^ 2 := by
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (Real.log X)⁻¹ ^ 2)
        linarith
      calc c * (Real.log (Real.log X)) ^ 2 * Real.log (1 + (Real.log X)⁻¹ ^ 2)
          ≤ c * (Real.log (Real.log X)) ^ 2 * ((Real.log X)⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left hlog1 (by positivity)
        _ = c * (Real.log (Real.log X)) ^ 2 / (Real.log X) ^ 2 := by
            rw [inv_pow, div_eq_mul_inv]
  have hα_lim : Tendsto α atTop (𝓝 1) := by
    have hexp : Tendsto (fun X => Real.exp (Real.log (α X))) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hlogα_zero
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hα_pos : 0 < α X := Real.rpow_pos_of_pos (by positivity) _
    exact Real.exp_log hα_pos
  have hα_ge1 : ∀ᶠ X : ℝ in atTop, 1 ≤ α X := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hshift := D_sum_div_shift_tendsto_one G S α hα_ge1 hα_lim
  have h1sub : Tendsto (fun X : ℝ => 1 - D_sum G S (X / α X) / D_sum G S X) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hshift
  obtain ⟨c0, _, X₀, hc0, _, hX₀_e, hlo, _⟩ := exists_D_sum_envelope G S
  refine h1sub.congr' ?_
  filter_upwards [eventually_ge_atTop X₀, hα_ge1] with X hX hα1
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_e.trans hX)
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) (hX₀_e.trans hX)
    rwa [Real.log_exp] at h
  have hDX_pos : 0 < D_sum G S X := by
    have h1 := hlo X hX
    have hlogpow : 0 < (Real.log X) ^ (tau G - 1) := pow_pos (by linarith) _
    exact lt_of_lt_of_le (by positivity) h1
  -- Partition `Icc 1 ⌊X⌋₊` into `m ≤ X / α X` (`Icc 1 ⌊X / α X⌋₊`) and `X / α X < m`.
  have hpart :
      D_sum G S (X / α X) +
        ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun (m : ℕ) => X / α X < (m : ℝ)), conductorWeight G S m =
      D_sum G S X := by
    unfold D_sum
    have hle : X / α X ≤ X := div_le_self hX_pos.le hα1
    have hfl_le : ⌊X / α X⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hle
    have hfilt1 : (Finset.Icc 1 ⌊X⌋₊).filter (fun (m : ℕ) => ¬ X / α X < (m : ℝ)) =
        Finset.Icc 1 ⌊X / α X⌋₊ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
      constructor
      · rintro ⟨⟨hm1, _⟩, hmle⟩
        exact ⟨hm1, Nat.le_floor hmle⟩
      · rintro ⟨hm1, hmfl⟩
        exact ⟨⟨hm1, hmfl.trans hfl_le⟩,
          (Nat.le_floor_iff (div_nonneg hX_pos.le (by linarith))).mp hmfl⟩
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊X⌋₊)
      (fun (m : ℕ) => X / α X < (m : ℝ)) (f := conductorWeight G S)
    rw [hfilt1] at hsplit
    linarith
  unfold eventProb
  have hdiv_eq :
      1 - D_sum G S (X / α X) / D_sum G S X =
        (D_sum G S X - D_sum G S (X / α X)) / D_sum G S X := by
    field_simp [hDX_pos.ne']
  rw [hdiv_eq]
  congr 1
  linarith

end EndpointShift

/-! ## 6. Two-copy Cauchy–Schwarz `r^{-1/3}` bound (`abelian.tex` `#L273-L279`) & large-prime scaling -/

section TwoCopyAndLargePrime

variable (G : Type*) [Group G] [Fintype G] [Nontrivial G]

/-- Pure prime-product power-saving bound: for any `θ < 1 / 2`, there exists `C > 0` such that
for every squarefree `r : ℕ`,
`2 ^ ω(r) * √(conductorWeight G S r / r) ≤ C * r ^ (-θ)`. -/
theorem two_pow_omega_mul_sqrt_weight_le (S : PrimeSet) {θ : ℝ} (hθ : θ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, Squarefree r →
      (2 : ℝ) ^ r.primeFactors.card * Real.sqrt (conductorWeight G S r / (r : ℝ)) ≤
        C * (r : ℝ) ^ (-θ) := by
  let δ : ℝ := 1 / 2 - θ
  have hδ_pos : 0 < δ := sub_pos.mpr hθ
  -- Choose cutoff `Q` such that `2 * √(|G|) ≤ q ^ δ` for all `q > Q`.
  let M_val : ℝ := 2 * Real.sqrt (Fintype.card G : ℝ)
  have hM_pos : 0 < M_val := by
    have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  let Q : ℕ := ⌈M_val ^ (1 / δ)⌉₊ + 1
  let badPrimes : Finset ℕ := (Finset.range (Q + 1)).filter Nat.Prime
  let C : ℝ := ∏ q ∈ badPrimes, max 1 M_val
  have hC_pos : 0 < C := Finset.prod_pos fun _ _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun r hr => ?_⟩
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr.ne_zero
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  -- Rewrite LHS * r^θ as a product over `q ∈ r.primeFactors`.
  have hr_prod : r = ∏ q ∈ r.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hr).symm
  have hr_prodR : (r : ℝ) = ∏ q ∈ r.primeFactors, (q : ℝ) := by
    conv_lhs => rw [hr_prod]
    rw [Nat.cast_prod]
  have hw_prod : conductorWeight G S r =
      ∏ q ∈ r.primeFactors, conductorWeight G S q := by
    rw [← Finset.prod_attach r.primeFactors (fun q => conductorWeight G S q)]
    conv_lhs => unfold conductorWeight sqfreeMult
    simp only [hr, ↓reduceIte]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hqp : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    exact (conductorWeight_prime G S ⟨q.1, hqp⟩).symm
  have hfactor :
      ((2 : ℝ) ^ r.primeFactors.card * Real.sqrt (conductorWeight G S r / (r : ℝ))) *
        (r : ℝ) ^ θ =
      ∏ q ∈ r.primeFactors, (2 * Real.sqrt (conductorWeight G S q) / (q : ℝ) ^ δ) := by
    have hsqrt_prod :
        Real.sqrt (conductorWeight G S r / (r : ℝ)) =
          ∏ q ∈ r.primeFactors, Real.sqrt (conductorWeight G S q) / (q : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hw_prod, hr_prodR, ← Finset.prod_div_distrib]
      have hnn : ∀ q ∈ r.primeFactors, 0 ≤ conductorWeight G S q / (q : ℝ) :=
        fun q _ => div_nonneg (conductorWeight_nonneg G S q) (Nat.cast_nonneg q)
      -- Prove `√(∏ f) = ∏ √f` by induction on `r.primeFactors`.
      have hsqrt_p : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ s, 0 ≤ f x) →
          Real.sqrt (∏ x ∈ s, f x) = ∏ x ∈ s, Real.sqrt (f x) := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.prod_insert hat, Finset.prod_insert hat,
              Real.sqrt_mul (hf a (Finset.mem_insert_self a t)),
              ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
      rw [hsqrt_p _ _ hnn]
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [Real.sqrt_div (conductorWeight_nonneg G S q), Real.sqrt_eq_rpow (q : ℝ), one_div]
    have hrpow_prod : ∀ (s : Finset ℕ) (e : ℝ), (∀ q ∈ s, (0 : ℝ) ≤ (q : ℝ)) →
        (∏ q ∈ s, (q : ℝ)) ^ e = ∏ q ∈ s, (q : ℝ) ^ e := by
      intro s e hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat,
            Real.mul_rpow (hs a (Finset.mem_insert_self a t))
              (Finset.prod_nonneg fun x hx => hs x (Finset.mem_insert_of_mem hx)),
            ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))]
    rw [hsqrt_prod, hr_prodR, hrpow_prod _ θ (fun _ _ => Nat.cast_nonneg _),
        ← Finset.prod_const (2 : ℝ), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos
    have hexp : (q : ℝ) ^ (1 / 2 : ℝ) = (q : ℝ) ^ δ * (q : ℝ) ^ θ := by
      rw [← Real.rpow_add hq_pos]
      congr 1; dsimp only [δ]; ring
    rw [hexp]
    have hqδ_ne : (q : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    have hqθ_ne : (q : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    field_simp [hqδ_ne, hqθ_ne]
  -- Bound each prime factor: `≤ 1` if `q ∉ badPrimes`, and `≤ max 1 M_val` if `q ∈ badPrimes`.
  have hterm_le : ∀ q ∈ r.primeFactors,
      2 * Real.sqrt (conductorWeight G S q) / (q : ℝ) ^ δ ≤
        if q ∈ badPrimes then max 1 M_val else 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hqp.pos
    have hw_le : conductorWeight G S q ≤ (Fintype.card G : ℝ) := by
      have h1 := conductorWeight_prime G S ⟨q, hqp⟩
      change conductorWeight G S q = (localWeight G S ⟨q, hqp⟩ : ℝ) at h1
      rw [h1]
      have : localWeight G S ⟨q, hqp⟩ ≤ Fintype.card G :=
        (localWeight_le_card_sub_one G S ⟨q, hqp⟩).trans (Nat.sub_le _ _)
      exact_mod_cast this
    have hnum_le : 2 * Real.sqrt (conductorWeight G S q) ≤ M_val :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw_le) (by norm_num)
    split_ifs with hbad
    · have hqδ_ge1 : 1 ≤ (q : ℝ) ^ δ := Real.one_le_rpow hq_ge1 hδ_pos.le
      calc 2 * Real.sqrt (conductorWeight G S q) / (q : ℝ) ^ δ
          ≤ M_val / 1 := div_le_div₀ hM_pos.le hnum_le zero_lt_one hqδ_ge1
        _ = M_val := div_one _
        _ ≤ max 1 M_val := le_max_right _ _
    · have hq_gt : Q < q := by
        by_contra hle
        push Not at hle
        exact hbad (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp⟩)
      have hM_le_qδ : M_val ≤ (q : ℝ) ^ δ := by
        have h1 : M_val ^ (1 / δ) ≤ (q : ℝ) := by
          have ha : M_val ^ (1 / δ) ≤ (⌈M_val ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
          have hb : (⌈M_val ^ (1 / δ)⌉₊ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_succ _
          have hc : (Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_gt.le
          linarith
        calc M_val = (M_val ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
          _ ≤ (q : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ_pos.le
      rw [div_le_one (Real.rpow_pos_of_pos hq_pos _)]
      exact hnum_le.trans hM_le_qδ
  have hprod_le :
      ∏ q ∈ r.primeFactors, (2 * Real.sqrt (conductorWeight G S q) / (q : ℝ) ^ δ) ≤ C := by
    have hle_prod : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
        (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
          (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
              (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
          (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
          ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))
    have hone_le_prod : ∀ (s : Finset ℕ) (f : ℕ → ℝ),
        (∀ x ∈ s, 1 ≤ f x) → 1 ≤ ∏ x ∈ s, f x := by
      intro s f hf
      have h := hle_prod s (fun _ => 1) f (fun _ _ => zero_le_one) hf
      simpa only [Finset.prod_const_one] using h
    calc ∏ q ∈ r.primeFactors, (2 * Real.sqrt (conductorWeight G S q) / (q : ℝ) ^ δ)
        ≤ ∏ q ∈ r.primeFactors, (if q ∈ badPrimes then max 1 M_val else 1) :=
          hle_prod _ _ _ (fun _ _ => by positivity) hterm_le
      _ = ∏ q ∈ r.primeFactors ∩ badPrimes, max 1 M_val := by
          rw [← Finset.prod_filter]
          exact Finset.prod_congr (by ext q; simp) fun _ _ => rfl
      _ ≤ ∏ q ∈ badPrimes, max 1 M_val := by
          have hsub : r.primeFactors ∩ badPrimes ⊆ badPrimes := Finset.inter_subset_right
          rw [← Finset.prod_sdiff hsub]
          have h1 : 1 ≤ ∏ q ∈ badPrimes \ (r.primeFactors ∩ badPrimes), max 1 M_val :=
            hone_le_prod _ _ fun _ _ => le_max_left _ _
          have h2 : 0 ≤ ∏ q ∈ r.primeFactors ∩ badPrimes, max 1 M_val :=
            Finset.prod_nonneg fun _ _ => by positivity
          nlinarith
  have hrθ_pos : 0 < (r : ℝ) ^ θ := Real.rpow_pos_of_pos hr_posR _
  calc (2 : ℝ) ^ r.primeFactors.card * Real.sqrt (conductorWeight G S r / (r : ℝ))
      = (((2 : ℝ) ^ r.primeFactors.card * Real.sqrt (conductorWeight G S r / (r : ℝ))) *
          (r : ℝ) ^ θ) * (r : ℝ) ^ (-θ) := by
        rw [mul_assoc, ← Real.rpow_add hr_posR, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ C * (r : ℝ) ^ (-θ) :=
        mul_le_mul_of_nonneg_right (hfactor ▸ hprod_le) (Real.rpow_pos_of_pos hr_posR _).le

/-- **`abelian.tex` `#L273-L279` (two-copy Cauchy–Schwarz bound):**
For any `θ < 1 / 2`, there exists `C > 0` such that eventually as `X → ∞`, for EVERY squarefree `r`,
`∑_{u ∣ r} √(divProb G S X u * divProb G S X (r / u)) ≤ C * r ^ (-θ)`. -/
theorem two_copy_cauchy_schwarz_le (S : PrimeSet) {θ : ℝ} (hθ : θ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ r : ℕ, Squarefree r →
      ∑ d ∈ r.divisors, Real.sqrt (divProb G S X d * divProb G S X (r / d)) ≤
        C * (r : ℝ) ^ (-θ) := by
  obtain ⟨C₁, hC₁, hdiv⟩ := divProb_le_const_mul G S
  obtain ⟨C₂, hC₂, hpow⟩ := two_pow_omega_mul_sqrt_weight_le G S hθ
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hdiv] with X hX r hr
  have hterm : ∀ d ∈ r.divisors,
      Real.sqrt (divProb G S X d * divProb G S X (r / d)) ≤
        C₁ * Real.sqrt (conductorWeight G S r / (r : ℝ)) := by
    intro d hd
    have hmem := Nat.mem_divisors.mp hd
    have hmul_eq : d * (r / d) = r := Nat.mul_div_cancel' hmem.1
    have hcop : Nat.Coprime d (r / d) := by
      have hsq : Squarefree (d * (r / d)) := by rwa [hmul_eq]
      exact (Nat.squarefree_mul_iff.mp hsq).1
    have hw_mul : conductorWeight G S d * conductorWeight G S (r / d) = conductorWeight G S r := by
      have h := (isMult_sqfreeMult (fun q => (localWeight G S q : ℝ))).mul d (r / d) hcop
      rw [hmul_eq] at h
      exact h.symm
    have h1 := hX d
    have h2 := hX (r / d)
    have h1_nn : 0 ≤ C₁ * (conductorWeight G S d / (d : ℝ)) :=
      mul_nonneg hC₁.le (div_nonneg (conductorWeight_nonneg G S d) (Nat.cast_nonneg d))
    have hprod : divProb G S X d * divProb G S X (r / d) ≤
        C₁ ^ 2 * (conductorWeight G S r / (r : ℝ)) := by
      have h := mul_le_mul h1 h2 (divProb_nonneg G S X _) h1_nn
      calc divProb G S X d * divProb G S X (r / d)
          ≤ C₁ * (conductorWeight G S d / (d : ℝ)) *
              (C₁ * (conductorWeight G S (r / d) / ((r / d : ℕ) : ℝ))) := h
        _ = C₁ ^ 2 * ((conductorWeight G S d * conductorWeight G S (r / d)) /
              ((d * (r / d) : ℕ) : ℝ)) := by rw [Nat.cast_mul]; ring
        _ = C₁ ^ 2 * (conductorWeight G S r / (r : ℝ)) := by rw [hw_mul, hmul_eq]
    calc Real.sqrt (divProb G S X d * divProb G S X (r / d))
        ≤ Real.sqrt (C₁ ^ 2 * (conductorWeight G S r / (r : ℝ))) := Real.sqrt_le_sqrt hprod
      _ = C₁ * Real.sqrt (conductorWeight G S r / (r : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC₁.le]
  have hcard_div : r.divisors.card = 2 ^ r.primeFactors.card := by
    rw [Nat.card_divisors hr.ne_zero]
    have hfac : ∀ q ∈ r.primeFactors, r.factorization q + 1 = 2 := by
      intro q hq
      have h1 : r.factorization q = 1 := by
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqd : q ∣ r := Nat.dvd_of_mem_primeFactors hq
        have hge1 : 1 ≤ r.factorization q :=
          (hqp.dvd_iff_one_le_factorization hr.ne_zero).mp hqd
        have hle1 : r.factorization q ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have hq2 : q ^ 2 ∣ r := (hqp.pow_dvd_iff_le_factorization hr.ne_zero).mpr (by omega)
          rw [sq] at hq2
          exact hqp.not_isUnit (hr q hq2)
        omega
      omega
    rw [Finset.prod_congr rfl hfac, Finset.prod_const]
  calc ∑ d ∈ r.divisors, Real.sqrt (divProb G S X d * divProb G S X (r / d))
      ≤ ∑ _d ∈ r.divisors, C₁ * Real.sqrt (conductorWeight G S r / (r : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (r.divisors.card : ℝ) * (C₁ * Real.sqrt (conductorWeight G S r / (r : ℝ))) := by simp
    _ = C₁ * ((2 : ℝ) ^ r.primeFactors.card * Real.sqrt (conductorWeight G S r / (r : ℝ))) := by
        rw [hcard_div, Nat.cast_pow, Nat.cast_ofNat]; ring
    _ ≤ C₁ * (C₂ * (r : ℝ) ^ (-θ)) := mul_le_mul_of_nonneg_left (hpow r hr) hC₁.le
    _ = (C₁ * C₂) * (r : ℝ) ^ (-θ) := by ring

/-- Exact `θ = 1 / 3` specialization of `abelian.tex` `#L276` & `elementary.tex` `#L260`. -/
theorem two_copy_cauchy_schwarz_one_third (S : PrimeSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ r : ℕ, Squarefree r →
      ∑ d ∈ r.divisors, Real.sqrt (divProb G S X d * divProb G S X (r / d)) ≤
        C * (r : ℝ) ^ (-(1 / 3 : ℝ)) :=
  two_copy_cauchy_schwarz_le G S (by norm_num)

/-- **`elementary.tex` `#L235-L245` (large-prime scaling up to `X^(1 - δ₀)`):**
For any fixed `δ₀ ∈ (0, 1)` (e.g. `δ₀ = 2/3` giving `q ≤ X^(1/3)`) and any `ε > 0`,
there exist `M : ℕ` and `X₀ ≥ e` such that for all `X ≥ X₀` and all primes `q` with
`M ≤ q` and `q ≤ X ^ (1 - δ₀)`:
`|divProb G S X q - (w_G(q) / q) * (1 - log q / log X) ^ (tau G - 1)| ≤ ε * (w_G(q) / q)`. -/
theorem divProb_large_prime_uniform (S : PrimeSet) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (X₀ : ℝ), Real.exp 1 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ q : Nat.Primes, M ≤ q.val → (q.val : ℝ) ≤ X ^ (1 - δ₀) →
        |divProb G S X q.val -
          ((localWeight G S q : ℝ) / (q.val : ℝ)) *
            (1 - Real.log (q.val : ℝ) / Real.log X) ^ (tau G - 1)| ≤
          ε * ((localWeight G S q : ℝ) / (q.val : ℝ)) := by
  obtain ⟨c, hc_pos, hlim⟩ := exists_hasLogPowerAsymptotic_D_sum G S
  obtain ⟨C₁, X₂, hC₁_pos, hX₂_e, hrem⟩ := D_sum_sub_D_coprime_div_le G S
  let k : ℕ := tau G - 1
  let ε₁ : ℝ := min (1 / 4) (ε / 8)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by linarith)
  have hε₁_le_quarter : ε₁ ≤ 1 / 4 := min_le_left _ _
  have hε₁_le_eps8 : ε₁ ≤ ε / 8 := min_le_right _ _
  have h1mε₁_pos : 0 < 1 - ε₁ := by linarith
  have h1pε₁_pos : 0 < 1 + ε₁ := by linarith
  have hmem : Set.Ioo (c * (1 - ε₁)) (c * (1 + ε₁)) ∈ 𝓝 c :=
    Ioo_mem_nhds (by nlinarith) (by nlinarith)
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp (hlim.eventually hmem)
  let Y₀ : ℝ := max Y₁ (Real.exp 1)
  have hY₀_ge_e : Real.exp 1 ≤ Y₀ := le_max_right _ _
  have hY₀_ge_Y₁ : Y₁ ≤ Y₀ := le_max_left _ _
  have hY₀_gt1 : 1 < Y₀ := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hY₀_ge_e
  let X₁ : ℝ := Y₀ ^ (1 / δ₀)
  have hX₁_ge_Y₀ : Y₀ ≤ X₁ := by
    calc Y₀ = Y₀ ^ (1 : ℝ) := (Real.rpow_one Y₀).symm
      _ ≤ Y₀ ^ (1 / δ₀) := Real.rpow_le_rpow_of_exponent_le hY₀_gt1.le ((one_le_div hδ₀).mpr hδ₀_lt.le)
  let X₀ : ℝ := max X₁ X₂
  have hX₀_e : Real.exp 1 ≤ X₀ := hY₀_ge_e.trans (hX₁_ge_Y₀.trans (le_max_left _ _))
  let M : ℕ := ⌈2 * C₁ / ε⌉₊ + 1
  refine ⟨M, X₀, hX₀_e, fun X hX q hqM hq_hi => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_e.trans hX)
  have hX_gt1 : 1 < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) (hX₀_e.trans hX)
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hq_pos : (0 : ℝ) < (q.val : ℝ) := Nat.cast_pos.mpr q.property.pos
  have hq_ge1 : (1 : ℝ) ≤ (q.val : ℝ) := Nat.one_le_cast.mpr q.property.pos
  -- Show `Y₀ ≤ X / q`.
  have hXq_ge_Y₀ : Y₀ ≤ X / (q.val : ℝ) := by
    have hXδ : Y₀ ≤ X ^ δ₀ := by
      have hXX₁ : Y₀ ^ (1 / δ₀) ≤ X := (le_max_left X₁ X₂).trans hX
      calc Y₀ = (Y₀ ^ (1 / δ₀)) ^ δ₀ := by
            rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hδ₀.ne', Real.rpow_one]
        _ ≤ X ^ δ₀ := Real.rpow_le_rpow (by positivity) hXX₁ hδ₀.le
    rw [le_div_iff₀ hq_pos]
    calc Y₀ * (q.val : ℝ) ≤ X ^ δ₀ * X ^ (1 - δ₀) :=
          mul_le_mul hXδ hq_hi hq_pos.le (by positivity)
      _ = X ^ (δ₀ + (1 - δ₀)) := (Real.rpow_add hX_pos _ _).symm
      _ = X := by rw [add_sub_cancel, Real.rpow_one]
  have hXq_gt1 : 1 < X / (q.val : ℝ) := lt_of_lt_of_le hY₀_gt1 hXq_ge_Y₀
  have hlogXq_pos : 0 < Real.log (X / (q.val : ℝ)) := Real.log_pos hXq_gt1
  have hlogXq_eq : Real.log (X / (q.val : ℝ)) / Real.log X = 1 - Real.log (q.val : ℝ) / Real.log X := by
    rw [Real.log_div hX_pos.ne' hq_pos.ne', sub_div, div_self hlogX_pos.ne']
  have hbase_nn : 0 ≤ 1 - Real.log (q.val : ℝ) / Real.log X := by
    rw [← hlogXq_eq]; exact div_nonneg hlogXq_pos.le hlogX_pos.le
  have hbase_le1 : 1 - Real.log (q.val : ℝ) / Real.log X ≤ 1 := by
    have : 0 ≤ Real.log (q.val : ℝ) / Real.log X :=
      div_nonneg (Real.log_nonneg hq_ge1) hlogX_pos.le
    linarith
  have hpow_le1 : (1 - Real.log (q.val : ℝ) / Real.log X) ^ k ≤ 1 := pow_le_one₀ hbase_nn hbase_le1
  have hpow_nn : 0 ≤ (1 - Real.log (q.val : ℝ) / Real.log X) ^ k := pow_nonneg hbase_nn k
  -- Piece 1: `|D_sum(X/q)/D_sum(X) - (1/q) * (1 - log q / log X)^k| ≤ (ε/2)/q`.
  have hX_den_pos : 0 < X * (Real.log X) ^ k := by positivity
  have hXq_den_pos : 0 < (X / (q.val : ℝ)) * (Real.log (X / (q.val : ℝ))) ^ k := by positivity
  have hX_bds := hY₁ X (hY₀_ge_Y₁.trans (hX₁_ge_Y₀.trans ((le_max_left _ _).trans hX)))
  have hXq_bds := hY₁ (X / (q.val : ℝ)) (hY₀_ge_Y₁.trans hXq_ge_Y₀)
  have hDX_lo := (le_div_iff₀ hX_den_pos).mp hX_bds.1.le
  have hDX_hi := (div_le_iff₀ hX_den_pos).mp hX_bds.2.le
  have hDXq_lo := (le_div_iff₀ hXq_den_pos).mp hXq_bds.1.le
  have hDXq_hi := (div_le_iff₀ hXq_den_pos).mp hXq_bds.2.le
  have hDX_pos : 0 < D_sum G S X := lt_of_lt_of_le (by positivity) hDX_lo
  let P_val : ℝ := (1 - Real.log (q.val : ℝ) / Real.log X) ^ k
  have hratio_hi : D_sum G S (X / (q.val : ℝ)) / D_sum G S X ≤
      ((1 + ε₁) / (1 - ε₁)) * P_val * (1 / (q.val : ℝ)) := by
    have h1 := div_le_div₀ (by positivity) hDXq_hi (by positivity) hDX_lo
    have h2 :
        (c * (1 + ε₁) * ((X / (q.val : ℝ)) * (Real.log (X / (q.val : ℝ))) ^ k)) /
        (c * (1 - ε₁) * (X * (Real.log X) ^ k)) =
        ((1 + ε₁) / (1 - ε₁)) * P_val * (1 / (q.val : ℝ)) := by
      dsimp only [P_val]; rw [← hlogXq_eq, div_pow]
      field_simp [hc_pos.ne', hX_pos.ne', hlogX_pos.ne', hq_pos.ne', h1mε₁_pos.ne']
    exact h2 ▸ h1
  have hratio_lo : ((1 - ε₁) / (1 + ε₁)) * P_val * (1 / (q.val : ℝ)) ≤
      D_sum G S (X / (q.val : ℝ)) / D_sum G S X := by
    have h1 := div_le_div₀ (D_sum_nonneg G S _) hDXq_lo hDX_pos hDX_hi
    have h2 :
        (c * (1 - ε₁) * ((X / (q.val : ℝ)) * (Real.log (X / (q.val : ℝ))) ^ k)) /
        (c * (1 + ε₁) * (X * (Real.log X) ^ k)) =
        ((1 - ε₁) / (1 + ε₁)) * P_val * (1 / (q.val : ℝ)) := by
      dsimp only [P_val]; rw [← hlogXq_eq, div_pow]
      field_simp [hc_pos.ne', hX_pos.ne', hlogX_pos.ne', hq_pos.ne', h1pε₁_pos.ne']
    exact h2 ▸ h1
  have hpiece1 :
      |D_sum G S (X / (q.val : ℝ)) / D_sum G S X - P_val * (1 / (q.val : ℝ))| ≤
        (ε / 2) / (q.val : ℝ) := by
    have hup : (1 + ε₁) / (1 - ε₁) - 1 ≤ ε / 2 := by
      have : (1 + ε₁) / (1 - ε₁) - 1 = 2 * ε₁ / (1 - ε₁) := by field_simp [h1mε₁_pos.ne']; ring
      rw [this, div_le_iff₀ h1mε₁_pos]
      nlinarith
    have hdn : 1 - (1 - ε₁) / (1 + ε₁) ≤ ε / 2 := by
      have : 1 - (1 - ε₁) / (1 + ε₁) = 2 * ε₁ / (1 + ε₁) := by field_simp [h1pε₁_pos.ne']; ring
      rw [this, div_le_iff₀ h1pε₁_pos]
      nlinarith
    rw [abs_le]
    constructor
    · have h1 : -((1 - (1 - ε₁) / (1 + ε₁)) * P_val * (1 / (q.val : ℝ))) ≤
          D_sum G S (X / (q.val : ℝ)) / D_sum G S X - P_val * (1 / (q.val : ℝ)) := by linarith
      have h2 : (1 - (1 - ε₁) / (1 + ε₁)) * P_val * (1 / (q.val : ℝ)) ≤ (ε / 2) / (q.val : ℝ) := by
        calc (1 - (1 - ε₁) / (1 + ε₁)) * P_val * (1 / (q.val : ℝ))
            ≤ (ε / 2) * 1 * (1 / (q.val : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul hdn hpow_le1 hpow_nn (by linarith)
          _ = (ε / 2) / (q.val : ℝ) := by ring
      linarith
    · have h1 : D_sum G S (X / (q.val : ℝ)) / D_sum G S X - P_val * (1 / (q.val : ℝ)) ≤
          ((1 + ε₁) / (1 - ε₁) - 1) * P_val * (1 / (q.val : ℝ)) := by linarith
      have h2 : ((1 + ε₁) / (1 - ε₁) - 1) * P_val * (1 / (q.val : ℝ)) ≤ (ε / 2) / (q.val : ℝ) := by
        calc ((1 + ε₁) / (1 - ε₁) - 1) * P_val * (1 / (q.val : ℝ))
            ≤ (ε / 2) * 1 * (1 / (q.val : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul hup hpow_le1 hpow_nn (by linarith)
          _ = (ε / 2) / (q.val : ℝ) := by ring
      linarith
  -- Piece 2: removal of multiples of `q`.
  have hpiece2_nn :
      0 ≤ (D_sum G S (X / (q.val : ℝ)) - D_coprime_sum G S q.val (X / (q.val : ℝ))) / D_sum G S X :=
    div_nonneg (sub_nonneg.mpr (D_coprime_sum_le_D_sum G S q.val _)) (D_sum_nonneg G S X)
  have hpiece2_hi :
      (D_sum G S (X / (q.val : ℝ)) - D_coprime_sum G S q.val (X / (q.val : ℝ))) / D_sum G S X ≤
        (ε / 2) / (q.val : ℝ) := by
    have h1 := hrem X ((le_max_right _ _).trans hX) q.val q.property.pos
    rw [q.property.primeFactors, Finset.sum_singleton] at h1
    have hq_ge : 2 * C₁ / ε ≤ (q.val : ℝ) := by
      have ha : 2 * C₁ / ε ≤ (⌈2 * C₁ / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hb : (⌈2 * C₁ / ε⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
      have hc : (M : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast hqM
      linarith
    have hC1q : C₁ * (1 / (q.val : ℝ)) ≤ ε / 2 := by
      have h := (div_le_iff₀ hε).mp hq_ge
      rw [mul_one_div, div_le_iff₀ hq_pos]
      linarith
    calc (D_sum G S (X / (q.val : ℝ)) - D_coprime_sum G S q.val (X / (q.val : ℝ))) / D_sum G S X
        ≤ C₁ * (1 / (q.val : ℝ)) / (q.val : ℝ) := h1
      _ ≤ (ε / 2) / (q.val : ℝ) := div_le_div_of_nonneg_right hC1q hq_pos.le
  have hpiece2 :
      |D_coprime_sum G S q.val (X / (q.val : ℝ)) / D_sum G S X -
        D_sum G S (X / (q.val : ℝ)) / D_sum G S X| ≤ (ε / 2) / (q.val : ℝ) := by
    have heq :
        D_coprime_sum G S q.val (X / (q.val : ℝ)) / D_sum G S X -
          D_sum G S (X / (q.val : ℝ)) / D_sum G S X =
        -((D_sum G S (X / (q.val : ℝ)) - D_coprime_sum G S q.val (X / (q.val : ℝ))) / D_sum G S X) := by
      ring
    rw [heq, abs_neg, abs_of_nonneg hpiece2_nn]
    exact hpiece2_hi
  have hcop_diff :
      |D_coprime_sum G S q.val (X / (q.val : ℝ)) / D_sum G S X - P_val * (1 / (q.val : ℝ))| ≤
        ε / (q.val : ℝ) := by
    have htri := abs_sub_le (D_coprime_sum G S q.val (X / (q.val : ℝ)) / D_sum G S X)
      (D_sum G S (X / (q.val : ℝ)) / D_sum G S X) (P_val * (1 / (q.val : ℝ)))
    linarith [show (ε / 2) / (q.val : ℝ) + (ε / 2) / (q.val : ℝ) = ε / (q.val : ℝ) by ring]
  have hfact :
      divProb G S X q.val - ((localWeight G S q : ℝ) / (q.val : ℝ)) * P_val =
      (localWeight G S q : ℝ) *
        (D_coprime_sum G S q.val (X / (q.val : ℝ)) / D_sum G S X - P_val * (1 / (q.val : ℝ))) := by
    unfold divProb
    rw [D_div_sum_eq_mul_D_coprime_sum G S q.val hX_pos.le, conductorWeight_prime G S q]
    ring
  rw [hfact, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc (localWeight G S q : ℝ) *
        |D_coprime_sum G S q.val (X / (q.val : ℝ)) / D_sum G S X - P_val * (1 / (q.val : ℝ))|
      ≤ (localWeight G S q : ℝ) * (ε / (q.val : ℝ)) :=
        mul_le_mul_of_nonneg_left hcop_diff (Nat.cast_nonneg _)
    _ = ε * ((localWeight G S q : ℝ) / (q.val : ℝ)) := by ring

end TwoCopyAndLargePrime

end ECPoints.Conductor

#print axioms ECPoints.Conductor.chebyshevTheta_le
#print axioms ECPoints.Conductor.sum_prime_inv_Ioc_le
#print axioms ECPoints.Conductor.sum_prime_inv_le_const_mul_log_log
#print axioms ECPoints.Conductor.sum_prime_inv_extreme_le
#print axioms ECPoints.Conductor.sum_prime_inv_short_interval_le
#print axioms ECPoints.Conductor.weightedExp_omega_le_const_mul_log_log
#print axioms ECPoints.Conductor.eventProb_omega_gt_T_sq_tendsto_zero
#print axioms ECPoints.Conductor.weightedExp_extreme_primes_le
#print axioms ECPoints.Conductor.eventProb_interval_collision_le
#print axioms ECPoints.Conductor.geometric_collision_rate_tendsto_zero
#print axioms ECPoints.Conductor.D_sum_div_shift_tendsto_one
#print axioms ECPoints.Conductor.eventProb_endpoint_shift_tendsto_zero
#print axioms ECPoints.Conductor.two_copy_cauchy_schwarz_le
#print axioms ECPoints.Conductor.two_copy_cauchy_schwarz_one_third
#print axioms ECPoints.Conductor.divProb_large_prime_uniform
