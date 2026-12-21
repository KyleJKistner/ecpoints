import Bridge.ConductorSieve
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Dirichlet convolution and Euler-tail asymptotics for conductor weights

Proves the elementary analytic machinery connecting Dedekind ideal-counting asymptotics
`∑_{N(I) ≤ x} 1 ~ κ · x` and Euler-factor tail matching to `HasLogPowerAsymptotic`
for `D_sum G S`:

1. **Abel summation & harmonic-log asymptotic (`sum_div_mul_log_pow_asymptotic`)**:
   If `partialSum a x / x → κ`, then for every `k : ℕ`,
   `(∑_{1 ≤ n ≤ x} (a n / n) * (log (x / n))^k) / (log x)^(k + 1) → κ / (k + 1)`.
   Proved via discrete summation by parts and the 1D mean value theorem (no Perron integrals
   or error-term hypotheses `O(x^(1 - δ))` required).
2. **Power-raising Dirichlet convolution (`hasLogPowerAsymptotic_dirichletConv_linear`)**:
   If `partialSum f x ~ c * x * (log x)^k`, `a ≥ 0`, and `partialSum a x ~ κ * x`, then
   `partialSum (dirichletConv f a) x ~ (c * κ / (k + 1)) * x * (log x)^(k + 1)`.
   Iterated to arbitrary finite lists (`hasLogPowerAsymptotic_listDirichletConv`).
3. **Euler-tail Dirichlet convolution (`hasLogPowerAsymptotic_dirichletConv_tail`)**:
   If `partialSum f x ~ c * x * (log x)^k`, `∑ |g n| / n < ∞`, and `G(1) = ∑_{n ≥ 1} g n / n > 0`,
   then `partialSum (dirichletConv f g) x ~ (c * G(1)) * x * (log x)^k` via dominated convergence.
4. **Application to `D_sum G S` (`hasLogPowerAsymptotic_D_sum_of_factorization`)**:
   Reduces `HasLogPowerAsymptotic (D_sum G S) (tau G - 1) c` to ideal-counting asymptotics
   on the `τ(G)` nontrivial cyclic subgroups and an absolutely convergent Euler tail `g`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology
open scoped Classical

/-! ## 1. Partial sums and Dirichlet convolution -/

/-- Partial sum `∑_{1 ≤ n ≤ x} f n`. -/
def partialSum (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n

/-- Dirichlet convolution `(f * g)(n) = ∑_{d ∣ n} f(d) g(n / d)`. -/
def dirichletConv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, f d * g (n / d)

theorem dirichletConv_zero (f g : ℕ → ℝ) : dirichletConv f g 0 = 0 := by
  simp [dirichletConv]

theorem dirichletConv_one (f g : ℕ → ℝ) : dirichletConv f g 1 = f 1 * g 1 := by
  simp [dirichletConv]

theorem dirichletConv_nonneg {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (n : ℕ) :
    0 ≤ dirichletConv f g n :=
  Finset.sum_nonneg fun d _ => mul_nonneg (hf d) (hg (n / d))

theorem dirichletConv_comm (f g : ℕ → ℝ) (n : ℕ) :
    dirichletConv f g n = dirichletConv g f n := by
  unfold dirichletConv
  refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hmem := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmem.1, hmem.2⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.mem_divisors.mp hd₁
    have h2 := Nat.mem_divisors.mp hd₂
    have hn : 0 < n := Nat.pos_of_ne_zero h1.2
    have hmul1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' h1.1
    have hmul2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' h2.1
    rw [heq] at hmul1
    have hd2pos : 0 < n / d₂ := Nat.div_pos (Nat.le_of_dvd hn h2.1) (Nat.pos_of_dvd_of_pos h2.1 hn)
    exact Nat.eq_of_mul_eq_mul_right hd2pos (hmul1.trans hmul2.symm)
  · intro b hb
    have hmem := Nat.mem_divisors.mp hb
    refine ⟨n / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmem.1, hmem.2⟩, ?_⟩
    exact Nat.div_div_self hmem.1 hmem.2
  · intro d hd
    have hmem := Nat.mem_divisors.mp hd
    rw [Nat.div_div_self hmem.1 hmem.2, mul_comm]

theorem partialSum_eq_sum_nat (f : ℕ → ℝ) (N : ℕ) :
    partialSum f (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, f n := by
  simp [partialSum]

theorem partialSum_zero (f : ℕ → ℝ) : partialSum f 0 = 0 := by
  simp [partialSum]

theorem partialSum_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (x : ℝ) :
    0 ≤ partialSum f x :=
  Finset.sum_nonneg fun n _ => hf n

theorem partialSum_mono {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {x y : ℝ} (hxy : x ≤ y) :
    partialSum f x ≤ partialSum f y := by
  unfold partialSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hf n)
  exact Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)

/-- Exact double-sum identity for Dirichlet convolution:
`∑_{1 ≤ m ≤ x} (f * g)(m) = ∑_{1 ≤ n ≤ x} g(n) * ∑_{1 ≤ d ≤ x / n} f(d)`. -/
theorem partialSum_dirichletConv (f g : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    partialSum (dirichletConv f g) x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * partialSum f (x / n) := by
  unfold partialSum dirichletConv
  have hfloor : ∀ n d : ℕ, 1 ≤ n → (d ≤ ⌊x / (n : ℝ)⌋₊ ↔ d * n ≤ ⌊x⌋₊) := by
    intro n d hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
    rw [Nat.le_floor_iff (div_nonneg hx hn0.le), Nat.le_floor_iff hx, le_div_iff₀ hn0]
    norm_cast
  -- Rewrite both sides as sums over `S = {(d, n) | 1 ≤ d, 1 ≤ n, d * n ≤ ⌊x⌋₊}`.
  let S : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 ⌊x⌋₊) ×ˢ (Finset.Icc 1 ⌊x⌋₊)).filter (fun p => p.1 * p.2 ≤ ⌊x⌋₊)
  have hLHS :
      (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ m.divisors, f d * g (m / d)) =
        ∑ p ∈ S, f p.1 * g p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (p.2, p.1 / p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
      obtain ⟨⟨hm1, hmx⟩, hd_dvd, hm0⟩ := hp
      have hmpos : 0 < p.1 := Nat.pos_of_ne_zero hm0
      have hd1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hd_dvd hmpos
      have hq1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hmpos hd_dvd) hd1
      have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hd_dvd
      have hdx : p.2 ≤ ⌊x⌋₊ := (Nat.le_of_dvd hmpos hd_dvd).trans hmx
      have hqx : p.1 / p.2 ≤ ⌊x⌋₊ := (Nat.div_le_self p.1 p.2).trans hmx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hd1, hdx⟩, ⟨hq1, hqx⟩⟩, hmul.le.trans hmx⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have hd : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
      have hm : p₁.1 = p₂.1 := by
        calc p₁.1 = p₁.2 * (p₁.1 / p₁.2) := (Nat.mul_div_cancel' hp₁.2.1).symm
          _ = p₂.2 * (p₂.1 / p₂.2) := by rw [hq, hd]
          _ = p₂.1 := Nat.mul_div_cancel' hp₂.2.1
      exact Sigma.ext hm (heq_of_eq hd)
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      obtain ⟨⟨⟨hd1, _⟩, ⟨hn1, _⟩⟩, hmulx⟩ := hq
      have hd0 : 0 < q.1 := hd1
      have hn0 : 0 < q.2 := hn1
      refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        refine ⟨⟨Nat.mul_pos hd0 hn0, hmulx⟩, dvd_mul_right q.1 q.2, (Nat.mul_pos hd0 hn0).ne'⟩
      · exact Prod.ext rfl (Nat.mul_div_cancel_left q.2 hd0)
    · intro _ _
      rfl
  have hRHS :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * ∑ d ∈ Finset.Icc 1 ⌊x / (n : ℝ)⌋₊, f d) =
        ∑ p ∈ S, f p.1 * g p.2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      obtain ⟨⟨hn1, hnx⟩, ⟨hd1, hdxn⟩⟩ := hp
      have hmulx : p.2 * p.1 ≤ ⌊x⌋₊ := (hfloor p.1 p.2 hn1).mp hdxn
      have hdx : p.2 ≤ ⌊x⌋₊ := (Nat.le_mul_of_pos_right p.2 hn1).trans hmulx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hd1, hdx⟩, ⟨hn1, hnx⟩⟩, hmulx⟩
    · intro p₁ _ p₂ _ heq
      exact Sigma.ext (congrArg Prod.snd heq) (heq_of_eq (congrArg Prod.fst heq))
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      obtain ⟨⟨⟨hd1, _⟩, ⟨hn1, hnx⟩⟩, hmulx⟩ := hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hn1, hnx⟩, ⟨hd1, (hfloor q.2 q.1 hn1).mpr hmulx⟩⟩
    · intro p _
      exact mul_comm _ _
  exact hLHS.trans hRHS.symm

/-! ## 2. Discrete Abel summation and harmonic-log asymptotics -/

/-- Discrete summation by parts for `1 ≤ n ≤ N`. -/
theorem abel_summation (a φ : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, a n * φ n) =
      partialSum a N * φ N +
        ∑ n ∈ Finset.Icc 1 (N - 1), partialSum a n * (φ n - φ (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [partialSum]
  | succ m hm ih =>
    have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem_m : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    have hps_succ : partialSum a (m + 1 : ℕ) = partialSum a m + a (m + 1) := by
      rw [partialSum_eq_sum_nat, partialSum_eq_sum_nat, hIcc_succ, Finset.sum_insert hnotmem,
          add_comm]
    rw [hIcc_succ, Finset.sum_insert hnotmem, ih, Nat.add_sub_cancel, hIcc_m,
        Finset.sum_insert hnotmem_m, hps_succ]
    ring

/-- The decreasing kernel `φ_x(t) = (log (x / t))^k / t`. -/
private def logKernel (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (Real.log (x / t)) ^ k / t

private lemma logKernel_nonneg {x t : ℝ} (k : ℕ) (ht0 : 0 < t) (htx : t ≤ x) :
    0 ≤ logKernel x k t := by
  unfold logKernel
  have h1 : 1 ≤ x / t := (one_le_div ht0).mpr htx
  exact div_nonneg (pow_nonneg (Real.log_nonneg h1) k) ht0.le

private lemma logKernel_antitone {x : ℝ} (k : ℕ) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) (ht₂x : t₂ ≤ x) :
    logKernel x k t₂ ≤ logKernel x k t₁ := by
  unfold logKernel
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
  have hdiv : x / t₂ ≤ x / t₁ := div_le_div_of_nonneg_left (ht₂.le.trans ht₂x) ht₁ h12
  have h1 : 1 ≤ x / t₂ := (one_le_div ht₂).mpr ht₂x
  have hlog : Real.log (x / t₂) ≤ Real.log (x / t₁) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) hdiv
  have hpow : (Real.log (x / t₂)) ^ k ≤ (Real.log (x / t₁)) ^ k :=
    pow_le_pow_left₀ (Real.log_nonneg h1) hlog k
  have hinv : t₂⁻¹ ≤ t₁⁻¹ := (inv_le_inv₀ ht₂ ht₁).mpr h12
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul hpow hinv (inv_nonneg.mpr ht₂.le)
    (pow_nonneg (Real.log_nonneg ((one_le_div ht₁).mpr (h12.trans ht₂x))) k)

/-- Antiderivative of `logKernel x k` on `(0, x]`. -/
private def logKernelAnti (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  - ((Real.log (x / t)) ^ (k + 1) / ((k : ℝ) + 1))

private lemma hasDerivAt_logKernelAnti {x t : ℝ} (k : ℕ) (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (logKernelAnti x k) (logKernel x k t) t := by
  have hsub : HasDerivAt (fun s : ℝ => Real.log x - Real.log s) (-(t⁻¹)) t := by
    simpa [Pi.sub_def] using (hasDerivAt_const t (Real.log x)).sub (Real.hasDerivAt_log ht.ne')
  have hpow := hsub.pow (k + 1)
  have hdiv := (hpow.div_const ((k : ℝ) + 1)).neg
  have hcongr : (fun s : ℝ => -((Real.log x - Real.log s) ^ (k + 1) / ((k : ℝ) + 1))) =ᶠ[𝓝 t]
      logKernelAnti x k := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp only [logKernelAnti, Real.log_div hx.ne' hs.ne']
  have hval :
      -(((k + 1 : ℕ) : ℝ) * (Real.log x - Real.log t) ^ (k + 1 - 1) * -t⁻¹ / ((k : ℝ) + 1)) =
        logKernel x k t := by
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [logKernel, Real.log_div hx.ne' ht.ne', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [hval] at hdiv
  exact hdiv.congr_of_eventuallyEq hcongr.symm

/-- Harmonic-log sum asymptotic:
`(∑_{1 ≤ n ≤ x} (log (x / n))^k / n) / (log x)^(k + 1) → 1 / (k + 1)`. -/
theorem harmonic_log_pow_asymptotic (k : ℕ) :
    Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Real.log (x / (n : ℝ))) ^ k / (n : ℝ)) /
          (Real.log x) ^ (k + 1))
      atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  -- Lower bound tends to `1 / (k + 1)`.
  have hlo : Tendsto
      (fun x : ℝ =>
        (1 - (Real.log 2 / Real.log x) ^ (k + 1)) / ((k : ℝ) + 1))
      atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
    have h0 : Tendsto (fun x : ℝ => (Real.log 2 / Real.log x) ^ (k + 1)) atTop (𝓝 0) := by
      simpa [zero_pow (Nat.succ_ne_zero k)] using
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).pow (k + 1)
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const ((k : ℝ) + 1)
    simpa only [sub_zero] using h1
  -- Upper bound tends to `1 / (k + 1)`.
  have hhi : Tendsto
      (fun x : ℝ =>
        (1 : ℝ) / Real.log x + 1 / ((k : ℝ) + 1))
      atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop).add
      (tendsto_const_nhds (x := 1 / ((k : ℝ) + 1)))
    simpa only [zero_add] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · -- Eventually lower bound holds.
    filter_upwards [eventually_gt_atTop (max 2 (Real.exp 1))] with x hx
    have hx2 : 2 < x := (le_max_left _ _).trans_lt hx
    have hxe : Real.exp 1 < x := (le_max_right _ _).trans_lt hx
    have hx0 : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog_pow_pos : 0 < (Real.log x) ^ (k + 1) := pow_pos hlog_pos _
    set N := ⌊x⌋₊
    have hN2 : 2 ≤ N := Nat.le_floor (by norm_cast; linarith)
    have hN1 : 1 ≤ N := by omega
    have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    -- MVT on each `[n, n + 1]` for `1 ≤ n ≤ N - 1`.
    have hstep : ∀ n ∈ Finset.Icc 1 (N - 1),
        logKernelAnti x k ((n : ℝ) + 1) - logKernelAnti x k (n : ℝ) ≤ logKernel x k (n : ℝ) := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1x : (n : ℝ) + 1 ≤ x := by
        have : n + 1 ≤ N := by omega
        exact_mod_cast (show ((n + 1 : ℕ) : ℝ) ≤ x from (Nat.cast_le.mpr this).trans hNx)
      have hcont : ContinuousOn (logKernelAnti x k) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
        intro s hs
        exact (hasDerivAt_logKernelAnti k hx0 (lt_of_lt_of_le hn0 hs.1)).continuousAt.continuousWithinAt
      have hderiv : ∀ s ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
          HasDerivAt (logKernelAnti x k) (logKernel x k s) s := fun s hs =>
        hasDerivAt_logKernelAnti k hx0 (hn0.trans hs.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (logKernelAnti x k) (logKernel x k)
        (by linarith : (n : ℝ) < (n : ℝ) + 1) hcont hderiv
      have hsub_eq : logKernelAnti x k ((n : ℝ) + 1) - logKernelAnti x k (n : ℝ) = logKernel x k c := by
        have h1 : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
        rw [h1, div_one] at hslope
        exact hslope.symm
      rw [hsub_eq]
      exact logKernel_antitone k hn0 hc.1.le (hc.2.le.trans hn1x)
    have htele :
        logKernelAnti x k (N : ℝ) - logKernelAnti x k 1 =
          ∑ n ∈ Finset.Icc 1 (N - 1),
            (logKernelAnti x k ((n : ℝ) + 1) - logKernelAnti x k (n : ℝ)) := by
      have hfun : ∀ m : ℕ, 1 ≤ m →
          logKernelAnti x k (m : ℝ) - logKernelAnti x k 1 =
            ∑ n ∈ Finset.Icc 1 (m - 1),
              (logKernelAnti x k ((n : ℝ) + 1) - logKernelAnti x k (n : ℝ)) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ r hr ihr =>
          have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : r ∉ Finset.Icc 1 (r - 1) := by simp; omega
          rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnot, ← ihr]
          push_cast
          ring
      exact hfun N hN1
    have hsum_ge :
        logKernelAnti x k (N : ℝ) - logKernelAnti x k 1 ≤
          ∑ n ∈ Finset.Icc 1 N, logKernel x k (n : ℝ) := by
      have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N ∉ Finset.Icc 1 (N - 1) := by simp; omega
      rw [htele, hIcc, Finset.sum_insert hnot]
      have hlast : 0 ≤ logKernel x k (N : ℝ) := logKernel_nonneg k hNpos hNx
      linarith [Finset.sum_le_sum hstep]
    -- Bound `x / N ≤ 2` since `N ≥ 2` and `x < N + 1`.
    have hxN_le : x / (N : ℝ) ≤ 2 := by
      have hlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
      rw [div_le_iff₀ hNpos]
      have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hxN_ge : 1 ≤ x / (N : ℝ) := (one_le_div hNpos).mpr hNx
    have hlog_xN : Real.log (x / (N : ℝ)) ≤ Real.log 2 :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one hxN_ge) hxN_le
    have hlog_xN_pow : (Real.log (x / (N : ℝ))) ^ (k + 1) ≤ (Real.log 2) ^ (k + 1) :=
      pow_le_pow_left₀ (Real.log_nonneg hxN_ge) hlog_xN (k + 1)
    have hanti_val :
        logKernelAnti x k (N : ℝ) - logKernelAnti x k 1 =
          ((Real.log x) ^ (k + 1) - (Real.log (x / (N : ℝ))) ^ (k + 1)) / ((k : ℝ) + 1) := by
      simp only [logKernelAnti, div_one]
      ring
    have hnum_ge :
        ((Real.log x) ^ (k + 1) - (Real.log 2) ^ (k + 1)) / ((k : ℝ) + 1) ≤
          ∑ n ∈ Finset.Icc 1 N, logKernel x k (n : ℝ) := by
      have h1 : ((Real.log x) ^ (k + 1) - (Real.log 2) ^ (k + 1)) / ((k : ℝ) + 1) ≤
          ((Real.log x) ^ (k + 1) - (Real.log (x / (N : ℝ))) ^ (k + 1)) / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith) hk_pos.le
      exact h1.trans (hanti_val ▸ hsum_ge)
    change (1 - (Real.log 2 / Real.log x) ^ (k + 1)) / ((k : ℝ) + 1) ≤
      (∑ n ∈ Finset.Icc 1 N, logKernel x k (n : ℝ)) / (Real.log x) ^ (k + 1)
    have hrew :
        (1 - (Real.log 2 / Real.log x) ^ (k + 1)) / ((k : ℝ) + 1) =
          (((Real.log x) ^ (k + 1) - (Real.log 2) ^ (k + 1)) / ((k : ℝ) + 1)) /
            (Real.log x) ^ (k + 1) := by
      rw [div_pow]
      field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum_ge hlog_pow_pos.le
  · -- Eventually upper bound holds.
    filter_upwards [eventually_gt_atTop (max 2 (Real.exp 1))] with x hx
    have hx2 : 2 < x := (le_max_left _ _).trans_lt hx
    have hx0 : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog_pow_pos : 0 < (Real.log x) ^ (k + 1) := pow_pos hlog_pos _
    set N := ⌊x⌋₊
    have hN2 : 2 ≤ N := Nat.le_floor (by norm_cast; linarith)
    have hN1 : 1 ≤ N := by omega
    have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hstep : ∀ n ∈ Finset.Icc 1 (N - 1),
        logKernel x k ((n : ℝ) + 1) ≤
          logKernelAnti x k ((n : ℝ) + 1) - logKernelAnti x k (n : ℝ) := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1x : (n : ℝ) + 1 ≤ x := by
        have : n + 1 ≤ N := by omega
        exact_mod_cast (show ((n + 1 : ℕ) : ℝ) ≤ x from (Nat.cast_le.mpr this).trans hNx)
      have hcont : ContinuousOn (logKernelAnti x k) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
        intro s hs
        exact (hasDerivAt_logKernelAnti k hx0 (lt_of_lt_of_le hn0 hs.1)).continuousAt.continuousWithinAt
      have hderiv : ∀ s ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
          HasDerivAt (logKernelAnti x k) (logKernel x k s) s := fun s hs =>
        hasDerivAt_logKernelAnti k hx0 (hn0.trans hs.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (logKernelAnti x k) (logKernel x k)
        (by linarith : (n : ℝ) < (n : ℝ) + 1) hcont hderiv
      have hsub_eq : logKernelAnti x k ((n : ℝ) + 1) - logKernelAnti x k (n : ℝ) = logKernel x k c := by
        have h1 : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
        rw [h1, div_one] at hslope
        exact hslope.symm
      rw [hsub_eq]
      exact logKernel_antitone k (hn0.trans hc.1) hc.2.le hn1x
    have htele :
        logKernelAnti x k (N : ℝ) - logKernelAnti x k 1 =
          ∑ n ∈ Finset.Icc 1 (N - 1),
            (logKernelAnti x k ((n : ℝ) + 1) - logKernelAnti x k (n : ℝ)) := by
      have hfun : ∀ m : ℕ, 1 ≤ m →
          logKernelAnti x k (m : ℝ) - logKernelAnti x k 1 =
            ∑ n ∈ Finset.Icc 1 (m - 1),
              (logKernelAnti x k ((n : ℝ) + 1) - logKernelAnti x k (n : ℝ)) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ r hr ihr =>
          have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : r ∉ Finset.Icc 1 (r - 1) := by simp; omega
          rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnot, ← ihr]
          push_cast
          ring
      exact hfun N hN1
    have hsum_split :
        (∑ n ∈ Finset.Icc 1 N, logKernel x k (n : ℝ)) =
          logKernel x k 1 + ∑ n ∈ Finset.Icc 1 (N - 1), logKernel x k ((n : ℝ) + 1) := by
      have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
      rw [hIcc, Finset.sum_insert hnot, Nat.cast_one]
      congr 1
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        refine ⟨m + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc]; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
          have : (j - 1) + 1 = j := by omega
          exact_mod_cast this
        rw [this]
    have hanti_le :
        logKernelAnti x k (N : ℝ) - logKernelAnti x k 1 ≤
          (Real.log x) ^ (k + 1) / ((k : ℝ) + 1) := by
      simp only [logKernelAnti, div_one]
      have hnonneg : 0 ≤ (Real.log (x / (N : ℝ))) ^ (k + 1) / ((k : ℝ) + 1) :=
        div_nonneg (pow_nonneg (Real.log_nonneg ((one_le_div hNpos).mpr hNx)) _) hk_pos.le
      linarith
    have hsum_le :
        (∑ n ∈ Finset.Icc 1 N, logKernel x k (n : ℝ)) ≤
          (Real.log x) ^ k + (Real.log x) ^ (k + 1) / ((k : ℝ) + 1) := by
      rw [hsum_split]
      have h1 : logKernel x k 1 = (Real.log x) ^ k := by simp [logKernel]
      rw [h1]
      have h2 := Finset.sum_le_sum hstep
      rw [← htele] at h2
      linarith
    change (∑ n ∈ Finset.Icc 1 N, logKernel x k (n : ℝ)) / (Real.log x) ^ (k + 1) ≤
      1 / Real.log x + 1 / ((k : ℝ) + 1)
    have hrew :
        1 / Real.log x + 1 / ((k : ℝ) + 1) =
          ((Real.log x) ^ k + (Real.log x) ^ (k + 1) / ((k : ℝ) + 1)) /
            (Real.log x) ^ (k + 1) := by
      rw [pow_succ]
      field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_right hsum_le hlog_pow_pos.le

/-- Weighted harmonic-log sum asymptotic by pure discrete Abel summation:
if `partialSum a n / n → κ` (no error term needed!), then for every `k : ℕ`,
`(∑_{1 ≤ n ≤ x} (a n / n) * (log (x / n))^k) / (log x)^(k + 1) → κ / (k + 1)`. -/
theorem sum_div_mul_log_pow_asymptotic {a : ℕ → ℝ} {κ : ℝ}
    (ha : Tendsto (fun n : ℕ => partialSum a (n : ℝ) / (n : ℝ)) atTop (𝓝 κ)) (k : ℕ) :
    Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) /
          (Real.log x) ^ (k + 1))
      atTop (𝓝 (κ / ((k : ℝ) + 1))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (4 * (1 / ((k : ℝ) + 1) + 1))
  have hδ : 0 < δ := by positivity
  -- Choose `N₀ ≥ 1` so that `|partialSum a n / n - κ| ≤ δ` for all `n ≥ N₀`.
  obtain ⟨N₀', hN₀'⟩ := Metric.tendsto_atTop.mp ha δ hδ
  set N₀ : ℕ := max N₀' 1
  have hN₀_ge : ∀ n : ℕ, N₀ ≤ n → |partialSum a (n : ℝ) - κ * (n : ℝ)| ≤ δ * (n : ℝ) := by
    intro n hn
    have hn' : N₀' ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdist : |partialSum a (n : ℝ) / (n : ℝ) - κ| < δ := by
      simpa [Real.dist_eq] using hN₀' n hn'
    have hmul : |partialSum a (n : ℝ) / (n : ℝ) - κ| * (n : ℝ) ≤ δ * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hdist.le hn_pos.le
    have hrew : |partialSum a (n : ℝ) / (n : ℝ) - κ| * (n : ℝ) =
        |partialSum a (n : ℝ) - κ * (n : ℝ)| := by
      calc |partialSum a (n : ℝ) / (n : ℝ) - κ| * (n : ℝ)
          = |partialSum a (n : ℝ) / (n : ℝ) - κ| * |(n : ℝ)| := by rw [abs_of_pos hn_pos]
        _ = |(partialSum a (n : ℝ) / (n : ℝ) - κ) * (n : ℝ)| := (abs_mul _ _).symm
        _ = |partialSum a (n : ℝ) - κ * (n : ℝ)| := by rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    exact hrew ▸ hmul
  -- Constant bound for the head `n < N₀`.
  let Chead : ℝ := ∑ n ∈ Finset.Icc 1 N₀, |partialSum a (n : ℝ) - κ * (n : ℝ)|
  have hChead_nonneg : 0 ≤ Chead := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Use `harmonic_log_pow_asymptotic k`.
  have hharm := harmonic_log_pow_asymptotic k
  -- Helper limits that go to 0 as `x → ∞`.
  have htail0 : Tendsto
      (fun x : ℝ =>
        ((Chead + (|κ| + δ) * (Real.log 2) ^ k) * (Real.log x) ^ k) /
          (Real.log x) ^ (k + 1))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => (Chead + (|κ| + δ) * (Real.log 2) ^ k) / Real.log x)
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    rw [pow_succ]
    field_simp
  have hfinal_err : Tendsto
      (fun x : ℝ =>
        |κ| * |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logKernel x k (n : ℝ)) / (Real.log x) ^ (k + 1) -
            1 / ((k : ℝ) + 1)| +
          δ * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logKernel x k (n : ℝ)) / (Real.log x) ^ (k + 1)) +
          ((Chead + (|κ| + δ) * (Real.log 2) ^ k) * (Real.log x) ^ k) / (Real.log x) ^ (k + 1) +
          ((|κ| + δ + 1) * (Real.log 2) ^ k) / (Real.log x) ^ (k + 1))
      atTop (𝓝 (0 + δ * (1 / ((k : ℝ) + 1)) + 0 + 0)) := by
    have h1 : Tendsto
        (fun x : ℝ =>
          |κ| * |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logKernel x k (n : ℝ)) / (Real.log x) ^ (k + 1) -
            1 / ((k : ℝ) + 1)|)
        atTop (𝓝 (|κ| * 0)) := by
      refine tendsto_const_nhds.mul ?_
      have := (hharm.sub (tendsto_const_nhds (x := 1 / ((k : ℝ) + 1)))).abs
      simpa [logKernel, sub_self] using this
    rw [mul_zero] at h1
    have h2 : Tendsto
        (fun x : ℝ =>
          δ * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, logKernel x k (n : ℝ)) / (Real.log x) ^ (k + 1)))
        atTop (𝓝 (δ * (1 / ((k : ℝ) + 1)))) := tendsto_const_nhds.mul hharm
    have h4 : Tendsto
        (fun x : ℝ => ((|κ| + δ + 1) * (Real.log 2) ^ k) / (Real.log x) ^ (k + 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp Real.tendsto_log_atTop)
    exact ((h1.add h2).add htail0).add h4
  have hlim_lt : 0 + δ * (1 / ((k : ℝ) + 1)) + 0 + 0 < ε := by
    simp only [zero_add, add_zero]
    have hfrac : 1 / ((k : ℝ) + 1) < 1 / ((k : ℝ) + 1) + 1 := by linarith
    have hmul : δ * (1 / ((k : ℝ) + 1)) < δ * (1 / ((k : ℝ) + 1) + 1) :=
      mul_lt_mul_of_pos_left hfrac hδ
    have hval : δ * (1 / ((k : ℝ) + 1) + 1) = ε / 4 := by
      dsimp [δ]
      have hpos : (1 : ℝ) / ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
      field_simp
    linarith
  have hev := (hfinal_err.eventually (Iio_mem_nhds hlim_lt)).and
    (eventually_ge_atTop (max ((N₀ : ℝ) + 2) (Real.exp 1)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun x hx => ?_⟩
  obtain ⟨hbound, hxbig⟩ := hX₀ x hx
  have hxN0 : (N₀ : ℝ) + 2 ≤ x := (le_max_left _ _).trans hxbig
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hxbig
  have hx0 : 0 < x := by linarith [Real.exp_pos (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hlog_pos : 0 < Real.log x := by linarith
  have hlog_pow_pos : 0 < (Real.log x) ^ (k + 1) := pow_pos hlog_pos _
  set N := ⌊x⌋₊
  have hNN0 : N₀ + 2 ≤ N := Nat.le_floor (by exact_mod_cast hxN0)
  have hN1 : 1 ≤ N := by omega
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- Apply Abel summation to `a` and to `fun _ => 1` with `φ n = logKernel x k n`.
  let φ : ℕ → ℝ := fun n => logKernel x k (n : ℝ)
  have hrew_sum :
      (∑ n ∈ Finset.Icc 1 N, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) =
        ∑ n ∈ Finset.Icc 1 N, a n * φ n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [φ, logKernel]
    ring
  have habel_a := abel_summation a φ hN1
  have habel_1 := abel_summation (fun _ => (1 : ℝ)) φ hN1
  have hps_1 : ∀ m : ℕ, partialSum (fun _ => (1 : ℝ)) (m : ℝ) = (m : ℝ) := by
    intro m
    rw [partialSum_eq_sum_nat]
    simp
  simp only [hps_1, one_mul] at habel_1
  -- Difference `(∑ a n φ n) - κ * (∑ φ n)`:
  have hdiff_eq :
      (∑ n ∈ Finset.Icc 1 N, a n * φ n) - κ * (∑ n ∈ Finset.Icc 1 N, φ n) =
        (partialSum a (N : ℝ) - κ * (N : ℝ)) * φ N +
          ∑ n ∈ Finset.Icc 1 (N - 1),
            (partialSum a (n : ℝ) - κ * (n : ℝ)) * (φ n - φ (n + 1)) := by
    rw [habel_a, habel_1, mul_add, Finset.mul_sum]
    have hsub :
        (∑ n ∈ Finset.Icc 1 (N - 1), partialSum a (n : ℝ) * (φ n - φ (n + 1))) -
          (∑ n ∈ Finset.Icc 1 (N - 1), κ * ((n : ℝ) * (φ n - φ (n + 1)))) =
        ∑ n ∈ Finset.Icc 1 (N - 1),
          (partialSum a (n : ℝ) - κ * (n : ℝ)) * (φ n - φ (n + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    linarith
  -- Step differences `φ n - φ (n + 1) ≥ 0` for `1 ≤ n ≤ N - 1`.
  have hdiff_nonneg : ∀ n ∈ Finset.Icc 1 (N - 1), 0 ≤ φ n - φ (n + 1) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1x : ((n + 1 : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr (by omega : n + 1 ≤ N)).trans hNx
    have hle := logKernel_antitone k hn0 (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) hn1x
    exact sub_nonneg.mpr hle
  -- Bound `φ n ≤ (Real.log x)^k` for `1 ≤ n ≤ N`.
  have hφ_le_logk : ∀ n ∈ Finset.Icc 1 N, φ n ≤ (Real.log x) ^ k := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.2).trans hNx
    have hle := logKernel_antitone k zero_lt_one hn1 hnx
    simpa [φ, logKernel] using hle
  have hφ_nonneg : ∀ n ∈ Finset.Icc 1 N, 0 ≤ φ n := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    exact logKernel_nonneg k (by exact_mod_cast (by omega : 0 < n))
      ((Nat.cast_le.mpr hn.2).trans hNx)
  -- Split `1..N-1` at `N₀`.
  have hsplit_sum :
      |∑ n ∈ Finset.Icc 1 (N - 1),
          (partialSum a (n : ℝ) - κ * (n : ℝ)) * (φ n - φ (n + 1))| ≤
        Chead * (Real.log x) ^ k + δ * (∑ n ∈ Finset.Icc 1 N, φ n) := by
    have hle1 :
        |∑ n ∈ Finset.Icc 1 (N - 1),
            (partialSum a (n : ℝ) - κ * (n : ℝ)) * (φ n - φ (n + 1))| ≤
          ∑ n ∈ Finset.Icc 1 (N - 1),
            |partialSum a (n : ℝ) - κ * (n : ℝ)| * (φ n - φ (n + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      rw [abs_mul, abs_of_nonneg (hdiff_nonneg n hn)]
    -- Partition `Icc 1 (N - 1)` into `n ≤ N₀` and `N₀ < n`.
    have hpart :
        (∑ n ∈ Finset.Icc 1 (N - 1),
            |partialSum a (n : ℝ) - κ * (n : ℝ)| * (φ n - φ (n + 1))) =
          (∑ n ∈ Finset.Icc 1 N₀,
            |partialSum a (n : ℝ) - κ * (n : ℝ)| * (φ n - φ (n + 1))) +
          (∑ n ∈ Finset.Icc (N₀ + 1) (N - 1),
            |partialSum a (n : ℝ) - κ * (n : ℝ)| * (φ n - φ (n + 1))) := by
      rw [← Finset.sum_union]
      · congr 1
        ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Icc] at hj1 hj2
        omega
    -- Head bound: `φ n - φ (n + 1) ≤ φ n ≤ (Real.log x)^k`.
    have hhead :
        (∑ n ∈ Finset.Icc 1 N₀,
            |partialSum a (n : ℝ) - κ * (n : ℝ)| * (φ n - φ (n + 1))) ≤
          Chead * (Real.log x) ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      have hnN : n ∈ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
      have hn1N : n + 1 ∈ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
      have hdle : φ n - φ (n + 1) ≤ (Real.log x) ^ k := by
        linarith [hφ_le_logk n hnN, hφ_nonneg (n + 1) hn1N]
      exact mul_le_mul_of_nonneg_left hdle (abs_nonneg _)
    -- Tail bound: `|A(n) - κ n| ≤ δ n` and `∑ n (φ n - φ(n+1)) = ∑ φ n - N φ N ≤ ∑ φ n`.
    have htail :
        (∑ n ∈ Finset.Icc (N₀ + 1) (N - 1),
            |partialSum a (n : ℝ) - κ * (n : ℝ)| * (φ n - φ (n + 1))) ≤
          δ * (∑ n ∈ Finset.Icc 1 N, φ n) := by
      have h1 :
          (∑ n ∈ Finset.Icc (N₀ + 1) (N - 1),
              |partialSum a (n : ℝ) - κ * (n : ℝ)| * (φ n - φ (n + 1))) ≤
            ∑ n ∈ Finset.Icc (N₀ + 1) (N - 1),
              (δ * (n : ℝ)) * (φ n - φ (n + 1)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        simp only [Finset.mem_Icc] at hn
        have hnN1 : n ∈ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; omega
        exact mul_le_mul_of_nonneg_right (hN₀_ge n (by omega)) (hdiff_nonneg n hnN1)
      have h2 :
          (∑ n ∈ Finset.Icc (N₀ + 1) (N - 1), (δ * (n : ℝ)) * (φ n - φ (n + 1))) ≤
            ∑ n ∈ Finset.Icc 1 (N - 1), (δ * (n : ℝ)) * (φ n - φ (n + 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j hj _
          exact mul_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg j)) (hdiff_nonneg j hj)
      have h3 :
          (∑ n ∈ Finset.Icc 1 (N - 1), (δ * (n : ℝ)) * (φ n - φ (n + 1))) =
            δ * ((∑ n ∈ Finset.Icc 1 N, φ n) - (N : ℝ) * φ N) := by
        have hsub : (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) * (φ n - φ (n + 1))) =
            (∑ n ∈ Finset.Icc 1 N, φ n) - (N : ℝ) * φ N := by linarith [habel_1]
        rw [← hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      have h4 : 0 ≤ (N : ℝ) * φ N :=
        mul_nonneg hNpos.le (hφ_nonneg N (by simp only [Finset.mem_Icc]; omega))
      calc
        _ ≤ _ := h1
        _ ≤ _ := h2
        _ = δ * ((∑ n ∈ Finset.Icc 1 N, φ n) - (N : ℝ) * φ N) := h3
        _ ≤ δ * (∑ n ∈ Finset.Icc 1 N, φ n) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ.le
    linarith
  -- Boundary term bound: `|(A(N) - κ N) φ N| ≤ δ * (log 2)^k`.
  have hbdry :
      |(partialSum a (N : ℝ) - κ * (N : ℝ)) * φ N| ≤
        (|κ| + δ + 1) * (Real.log 2) ^ k := by
    have hN_ge : N₀ ≤ N := by omega
    have hAN : |partialSum a (N : ℝ) - κ * (N : ℝ)| ≤ δ * (N : ℝ) := hN₀_ge N hN_ge
    have hxN_le : x / (N : ℝ) ≤ 2 := by
      have hlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
      rw [div_le_iff₀ hNpos]
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      linarith
    have hxN_ge : 1 ≤ x / (N : ℝ) := (one_le_div hNpos).mpr hNx
    have hlog2 : (Real.log (x / (N : ℝ))) ^ k ≤ (Real.log 2) ^ k :=
      pow_le_pow_left₀ (Real.log_nonneg hxN_ge)
        (Real.log_le_log (lt_of_lt_of_le zero_lt_one hxN_ge) hxN_le) k
    have hφN : φ N ≤ (Real.log 2) ^ k / (N : ℝ) :=
      div_le_div_of_nonneg_right hlog2 hNpos.le
    have hφN0 : 0 ≤ φ N := hφ_nonneg N (by simp only [Finset.mem_Icc]; omega)
    rw [abs_mul, abs_of_nonneg hφN0]
    calc
      |partialSum a (N : ℝ) - κ * (N : ℝ)| * φ N
          ≤ (δ * (N : ℝ)) * ((Real.log 2) ^ k / (N : ℝ)) :=
            mul_le_mul hAN hφN hφN0 (mul_nonneg hδ.le hNpos.le)
      _ = δ * (Real.log 2) ^ k := by field_simp
      _ ≤ (|κ| + δ + 1) * (Real.log 2) ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.log_nonneg (by norm_num)) k)
            linarith [abs_nonneg κ]
  -- Combine via triangle inequality.
  rw [Real.dist_eq, hrew_sum]
  have htri :
      |(∑ n ∈ Finset.Icc 1 N, a n * φ n) / (Real.log x) ^ (k + 1) - κ / ((k : ℝ) + 1)| ≤
        |κ| * |(∑ n ∈ Finset.Icc 1 N, φ n) / (Real.log x) ^ (k + 1) - 1 / ((k : ℝ) + 1)| +
          |(∑ n ∈ Finset.Icc 1 N, a n * φ n) - κ * (∑ n ∈ Finset.Icc 1 N, φ n)| /
            (Real.log x) ^ (k + 1) := by
    have hdecomp :
        (∑ n ∈ Finset.Icc 1 N, a n * φ n) / (Real.log x) ^ (k + 1) - κ / ((k : ℝ) + 1) =
          κ * ((∑ n ∈ Finset.Icc 1 N, φ n) / (Real.log x) ^ (k + 1) - 1 / ((k : ℝ) + 1)) +
            ((∑ n ∈ Finset.Icc 1 N, a n * φ n) - κ * (∑ n ∈ Finset.Icc 1 N, φ n)) /
              (Real.log x) ^ (k + 1) := by
      field_simp
      ring
    rw [hdecomp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos hlog_pow_pos]
  have hdiff_abs :
      |(∑ n ∈ Finset.Icc 1 N, a n * φ n) - κ * (∑ n ∈ Finset.Icc 1 N, φ n)| ≤
        (|κ| + δ + 1) * (Real.log 2) ^ k + Chead * (Real.log x) ^ k +
          δ * (∑ n ∈ Finset.Icc 1 N, φ n) := by
    rw [hdiff_eq]
    have h1 := abs_add_le ((partialSum a (N : ℝ) - κ * (N : ℝ)) * φ N)
      (∑ n ∈ Finset.Icc 1 (N - 1), (partialSum a (n : ℝ) - κ * (n : ℝ)) * (φ n - φ (n + 1)))
    linarith
  have hdiv_le :
      |(∑ n ∈ Finset.Icc 1 N, a n * φ n) - κ * (∑ n ∈ Finset.Icc 1 N, φ n)| /
          (Real.log x) ^ (k + 1) ≤
        δ * ((∑ n ∈ Finset.Icc 1 N, φ n) / (Real.log x) ^ (k + 1)) +
          ((Chead + (|κ| + δ) * (Real.log 2) ^ k) * (Real.log x) ^ k) / (Real.log x) ^ (k + 1) +
          ((|κ| + δ + 1) * (Real.log 2) ^ k) / (Real.log x) ^ (k + 1) := by
    have hnonneg_extra : 0 ≤ ((|κ| + δ) * (Real.log 2) ^ k) * (Real.log x) ^ k :=
      mul_nonneg (mul_nonneg (by linarith [abs_nonneg κ]) (pow_nonneg (Real.log_nonneg (by norm_num)) k))
        (pow_nonneg hlog_pos.le k)
    have hnum :
        |(∑ n ∈ Finset.Icc 1 N, a n * φ n) - κ * (∑ n ∈ Finset.Icc 1 N, φ n)| ≤
          δ * (∑ n ∈ Finset.Icc 1 N, φ n) +
            (Chead + (|κ| + δ) * (Real.log 2) ^ k) * (Real.log x) ^ k +
            (|κ| + δ + 1) * (Real.log 2) ^ k := by
      linarith
    have := div_le_div_of_nonneg_right hnum hlog_pow_pos.le
    simpa only [add_div, mul_div_assoc] using this
  linarith

/-! ## 3. Power-raising Dirichlet convolution (`k ↦ k + 1`) -/

/-- Convolving a function `f` with `partialSum f x ~ c x (log x)^k` against a nonnegative
function `a` with `partialSum a x ~ κ x` raises the logarithmic exponent by 1:
`partialSum (dirichletConv f a) x ~ (c * κ / (k + 1)) * x * (log x)^(k + 1)`. -/
theorem hasLogPowerAsymptotic_dirichletConv_linear
    {f a : ℕ → ℝ} {k : ℕ} {c κ : ℝ}
    (hf : HasLogPowerAsymptotic (partialSum f) k c)
    (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha : HasLogPowerAsymptotic (partialSum a) 0 κ) :
    HasLogPowerAsymptotic (partialSum (dirichletConv f a)) (k + 1)
      (c * κ / ((k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨by positivity [hf.1, ha.1], ?_⟩
  -- `partialSum a n / n → κ` along `ℕ`.
  have ha_nat : Tendsto (fun n : ℕ => partialSum a (n : ℝ) / (n : ℝ)) atTop (𝓝 κ) := by
    have h1 : Tendsto (fun x : ℝ => partialSum a x / x) atTop (𝓝 κ) := by
      simpa only [pow_zero, mul_one] using ha.2
    exact h1.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto
      (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) /
          (Real.log x) ^ (k + 1))
      atTop (𝓝 (κ / ((k : ℝ) + 1))) :=
    sum_div_mul_log_pow_asymptotic ha_nat k
  have ha_real : Tendsto (fun x : ℝ => partialSum a x / x) atTop (𝓝 κ) := by
    simpa only [pow_zero, mul_one] using ha.2
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (4 * (κ / ((k : ℝ) + 1) + 1))
  have hδ : 0 < δ := by positivity [ha.1]
  -- Choose `T ≥ 2` so that for all `y ≥ T`, `|partialSum f y - c y (log y)^k| ≤ δ y (log y)^k`.
  obtain ⟨T', hT'⟩ := Metric.tendsto_atTop.mp hf.2 δ hδ
  set T : ℝ := max T' 2
  have hT2 : 2 ≤ T := le_max_right _ _
  have hTpos : 0 < T := by linarith
  have hf_tail : ∀ y : ℝ, T ≤ y →
      |partialSum f y - c * y * (Real.log y) ^ k| ≤ δ * y * (Real.log y) ^ k := by
    intro y hy
    have hy' : T' ≤ y := (le_max_left _ _).trans hy
    have hy2 : 2 ≤ y := hT2.trans hy
    have hylog_pos : 0 < y * (Real.log y) ^ k :=
      mul_pos (by linarith) (pow_pos (Real.log_pos (by linarith)) k)
    have hdist : |partialSum f y / (y * (Real.log y) ^ k) - c| < δ := by
      simpa [Real.dist_eq] using hT' y hy'
    have hmul := mul_le_mul_of_nonneg_right hdist.le hylog_pos.le
    have hrew :
        |partialSum f y / (y * (Real.log y) ^ k) - c| * (y * (Real.log y) ^ k) =
          |partialSum f y - c * y * (Real.log y) ^ k| := by
      calc |partialSum f y / (y * (Real.log y) ^ k) - c| * (y * (Real.log y) ^ k)
          = |partialSum f y / (y * (Real.log y) ^ k) - c| * |y * (Real.log y) ^ k| := by
            rw [abs_of_pos hylog_pos]
        _ = |(partialSum f y / (y * (Real.log y) ^ k) - c) * (y * (Real.log y) ^ k)| :=
            (abs_mul _ _).symm
        _ = |partialSum f y - c * y * (Real.log y) ^ k| := by
            rw [sub_mul, div_mul_cancel₀ _ hylog_pos.ne', mul_assoc]
    rw [hrew] at hmul
    simpa only [mul_assoc] using hmul
  -- Constant bound on `|partialSum f y|` for `y ≤ T`.
  let MT : ℝ := ∑ m ∈ Finset.Icc 1 ⌊T⌋₊, |f m|
  have hMT_nonneg : 0 ≤ MT := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf_head : ∀ y : ℝ, y ≤ T → |partialSum f y| ≤ MT := by
    intro y hy
    unfold partialSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono hy))
      (fun _ _ _ => abs_nonneg _)
  -- Combine the asymptotic upper bound on the error.
  let J : ℝ → ℝ := fun x =>
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) /
      (Real.log x) ^ (k + 1)
  have herr_lim : Tendsto
      (fun x : ℝ =>
        |c * J x - c * κ / ((k : ℝ) + 1)| +
          δ * J x +
          (MT + c * T * (Real.log T) ^ k) * (partialSum a x / x) / (Real.log x) ^ (k + 1))
      atTop (𝓝 (0 + δ * (κ / ((k : ℝ) + 1)) + 0)) := by
    have h1 : Tendsto (fun x : ℝ => |c * J x - c * κ / ((k : ℝ) + 1)|) atTop (𝓝 0) := by
      have hmul : Tendsto (fun x : ℝ => c * J x) atTop (𝓝 (c * (κ / ((k : ℝ) + 1)))) :=
        tendsto_const_nhds.mul hJ
      rw [← mul_div_assoc] at hmul
      have hsub := (hmul.sub (tendsto_const_nhds (x := c * κ / ((k : ℝ) + 1)))).abs
      simpa only [sub_self, abs_zero] using hsub
    have h2 : Tendsto (fun x : ℝ => δ * J x) atTop (𝓝 (δ * (κ / ((k : ℝ) + 1)))) :=
      tendsto_const_nhds.mul hJ
    have h3 : Tendsto
        (fun x : ℝ =>
          (MT + c * T * (Real.log T) ^ k) * (partialSum a x / x) / (Real.log x) ^ (k + 1))
        atTop (𝓝 0) := by
      have hnum : Tendsto
          (fun x : ℝ => (MT + c * T * (Real.log T) ^ k) * (partialSum a x / x))
          atTop (𝓝 ((MT + c * T * (Real.log T) ^ k) * κ)) :=
        tendsto_const_nhds.mul ha_real
      have hden : Tendsto (fun x : ℝ => ((Real.log x) ^ (k + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp Real.tendsto_log_atTop)
      simpa [div_eq_mul_inv] using hnum.mul hden
    exact (h1.add h2).add h3
  have hlim_lt : 0 + δ * (κ / ((k : ℝ) + 1)) + 0 < ε := by
    simp only [zero_add, add_zero]
    have hfrac : κ / ((k : ℝ) + 1) < κ / ((k : ℝ) + 1) + 1 := by linarith
    have hmul : δ * (κ / ((k : ℝ) + 1)) < δ * (κ / ((k : ℝ) + 1) + 1) :=
      mul_lt_mul_of_pos_left hfrac hδ
    have hval : δ * (κ / ((k : ℝ) + 1) + 1) = ε / 4 := by
      dsimp [δ]
      have hpos : κ / ((k : ℝ) + 1) + 1 ≠ 0 := by positivity [ha.1]
      have hpos2 : κ + ((k : ℝ) + 1) ≠ 0 := by positivity [ha.1]
      field_simp
    linarith
  have hev := (herr_lim.eventually (Iio_mem_nhds hlim_lt)).and
    (eventually_ge_atTop (max (2 * T) (Real.exp 1)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun x hx => ?_⟩
  obtain ⟨hbound, hxbig⟩ := hX₀ x hx
  have hx2T : 2 * T ≤ x := (le_max_left _ _).trans hxbig
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hxbig
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := by
    have : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hxe
    linarith
  have hden_pos : 0 < x * (Real.log x) ^ (k + 1) :=
    mul_pos hx0 (pow_pos hlog_pos _)
  set N := ⌊x⌋₊
  set M := ⌊x / T⌋₊
  have hMN : M ≤ N := Nat.floor_mono (div_le_self hx0.le (by linarith))
  -- Split `Finset.Icc 1 N` into `S₁ = Icc 1 M` (`x / n ≥ T`) and `S₂ = Icc (M + 1) N` (`x / n < T`).
  let S₁ := Finset.Icc 1 M
  let S₂ := Finset.Icc (M + 1) N
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [S₁, S₂, Finset.mem_Icc] at h1 h2
    omega
  have hunion : Finset.Icc 1 N = S₁ ∪ S₂ := by
    ext n; simp only [S₁, S₂, Finset.mem_union, Finset.mem_Icc]; omega
  -- Exact sum decomposition:
  rw [Real.dist_eq, partialSum_dirichletConv f a hx0.le]
  have hconv_split :
      (∑ n ∈ Finset.Icc 1 N, a n * partialSum f (x / (n : ℝ))) =
        (∑ n ∈ S₁, a n * partialSum f (x / (n : ℝ))) +
        (∑ n ∈ S₂, a n * partialSum f (x / (n : ℝ))) := by
    rw [hunion, Finset.sum_union hdisj]
  have hJ_split :
      c * x * (∑ n ∈ Finset.Icc 1 N, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) =
        c * x * (∑ n ∈ S₁, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) +
        c * x * (∑ n ∈ S₂, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) := by
    rw [hunion, Finset.sum_union hdisj, mul_add]
  -- Bound on `S₁`:
  have hS₁ :
      |(∑ n ∈ S₁, a n * partialSum f (x / (n : ℝ))) -
        c * x * (∑ n ∈ S₁, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k)| ≤
        δ * x * (∑ n ∈ Finset.Icc 1 N, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm :
        (∑ n ∈ S₁, |a n * partialSum f (x / (n : ℝ)) -
            c * x * ((a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k)|) ≤
          ∑ n ∈ S₁, δ * x * ((a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) := by
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [S₁, Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_le : (n : ℝ) ≤ x / T :=
        (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (div_nonneg hx0.le hTpos.le))
      have hxn_ge : T ≤ x / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        rw [le_div_iff₀ hTpos] at hn_le
        linarith
      have hfac :
          a n * partialSum f (x / (n : ℝ)) -
              c * x * ((a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) =
            a n * (partialSum f (x / (n : ℝ)) -
              c * (x / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) := by
        field_simp
      rw [hfac, abs_mul, abs_of_nonneg (ha_nonneg n)]
      have hft := hf_tail (x / (n : ℝ)) hxn_ge
      calc
        a n * |partialSum f (x / (n : ℝ)) - c * (x / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k|
            ≤ a n * (δ * (x / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) :=
              mul_le_mul_of_nonneg_left hft (ha_nonneg n)
        _ = δ * x * ((a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) := by field_simp
    refine hterm.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hδ.le hx0.le)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn; simp only [S₁, Finset.mem_Icc] at hn ⊢; omega
    · intro n hn _
      simp only [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hx0.le)
      exact mul_nonneg (div_nonneg (ha_nonneg n) hn_pos.le)
        (pow_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr hnx)) k)
  -- Bound on `S₂` for `a n * partialSum f (x / n)`:
  have hS₂_f :
      |∑ n ∈ S₂, a n * partialSum f (x / (n : ℝ))| ≤ MT * partialSum a x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 :
        (∑ n ∈ S₂, |a n * partialSum f (x / (n : ℝ))|) ≤
          ∑ n ∈ S₂, MT * a n := by
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [S₂, Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_gt : x / T < (n : ℝ) := by
        have hlt : x / T < (M : ℝ) + 1 := Nat.lt_floor_add_one (x / T)
        have hle : ((M + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn.1
        push_cast at hle
        linarith
      have hxn_le : x / (n : ℝ) ≤ T := by
        rw [div_le_iff₀ hn_pos]
        rw [div_lt_iff₀ hTpos] at hn_gt
        linarith
      rw [abs_mul, abs_of_nonneg (ha_nonneg n), mul_comm MT (a n)]
      exact mul_le_mul_of_nonneg_left (hf_head (x / (n : ℝ)) hxn_le) (ha_nonneg n)
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hMT_nonneg
    unfold partialSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ha_nonneg _)
    intro n hn; simp only [S₂, Finset.mem_Icc] at hn ⊢; omega
  -- Bound on `S₂` for `c * x * (a n / n) * (log (x / n))^k`:
  have hS₂_J :
      |c * x * (∑ n ∈ S₂, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k)| ≤
        c * T * (Real.log T) ^ k * partialSum a x := by
    have hsum_nonneg :
        0 ≤ ∑ n ∈ S₂, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k := by
      refine Finset.sum_nonneg fun n hn => ?_
      simp only [S₂, Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hx0.le)
      exact mul_nonneg (div_nonneg (ha_nonneg n) hn_pos.le)
        (pow_nonneg (Real.log_nonneg ((one_le_div hn_pos).mpr hnx)) k)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hf.1.le hx0.le) hsum_nonneg)]
    rw [Finset.mul_sum]
    have h1 :
        (∑ n ∈ S₂, c * x * ((a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k)) ≤
          ∑ n ∈ S₂, (c * T * (Real.log T) ^ k) * a n := by
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [S₂, Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hx0.le)
      have hn_gt : x / T < (n : ℝ) := by
        have hlt : x / T < (M : ℝ) + 1 := Nat.lt_floor_add_one (x / T)
        have hle : ((M + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn.1
        push_cast at hle
        linarith
      have hxn_le : x / (n : ℝ) ≤ T := by
        rw [div_le_iff₀ hn_pos]
        rw [div_lt_iff₀ hTpos] at hn_gt
        linarith
      have hxn_ge : 1 ≤ x / (n : ℝ) := (one_le_div hn_pos).mpr hnx
      have hlog_le : (Real.log (x / (n : ℝ))) ^ k ≤ (Real.log T) ^ k :=
        pow_le_pow_left₀ (Real.log_nonneg hxn_ge)
          (Real.log_le_log (lt_of_lt_of_le zero_lt_one hxn_ge) hxn_le) k
      have hrew :
          c * x * ((a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) =
            c * (x / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k * a n := by
        field_simp
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (ha_nonneg n)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hxn_le hf.1.le) hlog_le
        (pow_nonneg (Real.log_nonneg hxn_ge) k) (mul_nonneg hf.1.le hTpos.le)
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg hf.1.le hTpos.le) (pow_nonneg (Real.log_nonneg (by linarith)) k))
    unfold partialSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ha_nonneg _)
    intro n hn; simp only [S₂, Finset.mem_Icc] at hn ⊢; omega
  -- Combine all bounds and divide by `x * (Real.log x)^(k + 1)`.
  have hmain_diff :
      |(∑ n ∈ Finset.Icc 1 N, a n * partialSum f (x / (n : ℝ))) -
        c * x * (∑ n ∈ Finset.Icc 1 N, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k)| ≤
        δ * x * (∑ n ∈ Finset.Icc 1 N, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) +
          (MT + c * T * (Real.log T) ^ k) * partialSum a x := by
    have heq :
        (∑ n ∈ Finset.Icc 1 N, a n * partialSum f (x / (n : ℝ))) -
          c * x * (∑ n ∈ Finset.Icc 1 N, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) =
          ((∑ n ∈ S₁, a n * partialSum f (x / (n : ℝ))) -
            c * x * (∑ n ∈ S₁, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k)) +
          (∑ n ∈ S₂, a n * partialSum f (x / (n : ℝ))) +
          (-(c * x * (∑ n ∈ S₂, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k))) := by
      rw [hconv_split, hJ_split]
      ring
    rw [heq]
    have h1 := abs_add_le
      (((∑ n ∈ S₁, a n * partialSum f (x / (n : ℝ))) -
        c * x * (∑ n ∈ S₁, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k)) +
        (∑ n ∈ S₂, a n * partialSum f (x / (n : ℝ))))
      (-(c * x * (∑ n ∈ S₂, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k)))
    have h2 := abs_add_le
      ((∑ n ∈ S₁, a n * partialSum f (x / (n : ℝ))) -
        c * x * (∑ n ∈ S₁, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k))
      (∑ n ∈ S₂, a n * partialSum f (x / (n : ℝ)))
    rw [abs_neg] at h1
    linarith
  have hdiv :
      |(∑ n ∈ Finset.Icc 1 N, a n * partialSum f (x / (n : ℝ))) / (x * (Real.log x) ^ (k + 1)) -
        c * J x| ≤
        δ * J x +
          (MT + c * T * (Real.log T) ^ k) * (partialSum a x / x) / (Real.log x) ^ (k + 1) := by
    have hrew_l :
        (∑ n ∈ Finset.Icc 1 N, a n * partialSum f (x / (n : ℝ))) / (x * (Real.log x) ^ (k + 1)) -
          c * J x =
        ((∑ n ∈ Finset.Icc 1 N, a n * partialSum f (x / (n : ℝ))) -
          c * x * (∑ n ∈ Finset.Icc 1 N, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k)) /
          (x * (Real.log x) ^ (k + 1)) := by
      dsimp [J, N]
      have hx_ne : x ≠ 0 := hx0.ne'
      have hl_ne : (Real.log x) ^ (k + 1) ≠ 0 := (pow_pos hlog_pos _).ne'
      field_simp
    have hrew_r :
        (δ * x * (∑ n ∈ Finset.Icc 1 N, (a n / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k) +
          (MT + c * T * (Real.log T) ^ k) * partialSum a x) / (x * (Real.log x) ^ (k + 1)) =
        δ * J x +
          (MT + c * T * (Real.log T) ^ k) * (partialSum a x / x) / (Real.log x) ^ (k + 1) := by
      dsimp [J, N]
      have hx_ne : x ≠ 0 := hx0.ne'
      have hl_ne : (Real.log x) ^ (k + 1) ≠ 0 := (pow_pos hlog_pos _).ne'
      field_simp
    rw [hrew_l, abs_div, abs_of_pos hden_pos, ← hrew_r]
    exact div_le_div_of_nonneg_right hmain_diff hden_pos.le
  have htri :
      |(∑ n ∈ Finset.Icc 1 N, a n * partialSum f (x / (n : ℝ))) / (x * (Real.log x) ^ (k + 1)) -
        c * κ / ((k : ℝ) + 1)| ≤
        |(∑ n ∈ Finset.Icc 1 N, a n * partialSum f (x / (n : ℝ))) / (x * (Real.log x) ^ (k + 1)) -
          c * J x| +
        |c * J x - c * κ / ((k : ℝ) + 1)| := by
    have : (∑ n ∈ Finset.Icc 1 N, a n * partialSum f (x / (n : ℝ))) / (x * (Real.log x) ^ (k + 1)) -
        c * κ / ((k : ℝ) + 1) =
        ((∑ n ∈ Finset.Icc 1 N, a n * partialSum f (x / (n : ℝ))) / (x * (Real.log x) ^ (k + 1)) -
          c * J x) + (c * J x - c * κ / ((k : ℝ) + 1)) := by ring
    rw [this]
    exact abs_add_le _ _
  linarith

/-- Iterated Dirichlet convolution of a list of arithmetic functions. -/
def listDirichletConv : List (ℕ → ℝ) → (ℕ → ℝ)
  | [] => fun n => if n = 1 then 1 else 0
  | [a] => a
  | a :: b :: rest => dirichletConv (listDirichletConv (b :: rest)) a

theorem listDirichletConv_nonneg :
    ∀ L : List (ℕ → ℝ), (∀ a ∈ L, ∀ n, 0 ≤ a n) → ∀ n, 0 ≤ listDirichletConv L n
  | [], _, n => by
    simp only [listDirichletConv]
    split_ifs <;> norm_num
  | [a], h, n => h a (by simp) n
  | a :: b :: rest, h, n =>
    dirichletConv_nonneg
      (listDirichletConv_nonneg (b :: rest) fun f hf => h f (List.mem_cons_of_mem a hf))
      (h a (by simp)) n

/-- Iterated convolution of `r ≥ 1` nonnegative functions with linear asymptotics `κ_i * x`
has `HasLogPowerAsymptotic` of degree `r - 1` and leading constant `(∏ κ_i) / (r - 1)!`. -/
theorem hasLogPowerAsymptotic_listDirichletConv :
    ∀ (L : List (ℕ → ℝ)) (κ : List ℝ),
      L ≠ [] →
      (hlen : L.length = κ.length) →
      (∀ i (hi : i < L.length), ∀ n, 0 ≤ L[i] n) →
      (∀ i (hi : i < L.length),
        HasLogPowerAsymptotic (partialSum L[i]) 0 (κ[i]'(hlen ▸ hi))) →
      HasLogPowerAsymptotic (partialSum (listDirichletConv L)) (L.length - 1)
        (κ.prod / (Nat.factorial (L.length - 1) : ℝ))
  | [], _, hne, _, _, _ => absurd rfl hne
  | [a], [k₀], _, _, _, hasymp => by
    have h0 := hasymp 0 (by simp)
    simpa [listDirichletConv] using h0
  | [a], [], _, hlen, _, _ => by simp at hlen
  | [a], _ :: _ :: _, _, hlen, _, _ => by simp at hlen
  | a :: b :: rest, [], _, hlen, _, _ => by simp at hlen
  | a :: b :: rest, k₀ :: krest, _, hlen, hnonneg, hasymp => by
    have hlen' : (b :: rest).length = krest.length := by simpa using hlen
    have ih := hasLogPowerAsymptotic_listDirichletConv (b :: rest) krest
      (List.cons_ne_nil b rest) hlen'
      (fun i hi => hnonneg (i + 1) (by simpa using Nat.succ_lt_succ hi))
      (fun i hi => hasymp (i + 1) (by simpa using Nat.succ_lt_succ hi))
    have ha0 : HasLogPowerAsymptotic (partialSum a) 0 k₀ := hasymp 0 (by simp)
    have ha_nn : ∀ n, 0 ≤ a n := hnonneg 0 (by simp)
    have hstep := hasLogPowerAsymptotic_dirichletConv_linear ih ha_nn ha0
    have hdeg : (b :: rest).length - 1 + 1 = (a :: b :: rest).length - 1 := by
      simp
    have hconst :
        krest.prod / (Nat.factorial ((b :: rest).length - 1) : ℝ) * k₀ /
          (((b :: rest).length - 1 : ℕ) + 1 : ℝ) =
        (k₀ :: krest).prod / (Nat.factorial ((a :: b :: rest).length - 1) : ℝ) := by
      have hfac :
          Nat.factorial ((a :: b :: rest).length - 1) =
            ((b :: rest).length - 1 + 1) * Nat.factorial ((b :: rest).length - 1) := by
        rw [← hdeg, Nat.factorial_succ]
      rw [List.prod_cons, hfac, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac_ne : (Nat.factorial ((b :: rest).length - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsucc_ne : (((b :: rest).length - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hdeg, hconst] at hstep
    exact hstep

/-! ## 4. Euler-tail Dirichlet convolution (`k ↦ k`) -/

/-- Any partial sum satisfying `HasLogPowerAsymptotic (partialSum f) k c` admits a uniform
global bound `|partialSum f y| ≤ B * y * (1 + log y)^k` for all `y ≥ 1`. -/
theorem exists_bound_of_hasLogPowerAsymptotic {f : ℕ → ℝ} {k : ℕ} {c : ℝ}
    (hf : HasLogPowerAsymptotic (partialSum f) k c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 1 ≤ y →
      |partialSum f y| ≤ B * y * (1 + Real.log y) ^ k := by
  obtain ⟨M', hM'⟩ := Metric.tendsto_atTop.mp hf.2 1 zero_lt_one
  set M : ℝ := max M' (Real.exp 1)
  have hM_ge : Real.exp 1 ≤ M := le_max_right _ _
  let B₀ : ℝ := ∑ m ∈ Finset.Icc 1 ⌊M⌋₊, |f m|
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max B₀ (c + 1), le_trans hB₀ (le_max_left _ _), fun y hy1 => ?_⟩
  by_cases hyM : y ≤ M
  · have hle : |partialSum f y| ≤ B₀ := by
      unfold partialSum
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.floor_mono hyM))
        (fun _ _ _ => abs_nonneg _)
    have h1 : 1 ≤ y * (1 + Real.log y) ^ k := by
      have hlog : 0 ≤ Real.log y := Real.log_nonneg hy1
      have hpow : 1 ≤ (1 + Real.log y) ^ k := one_le_pow₀ (by linarith)
      nlinarith
    have hB : B₀ ≤ max B₀ (c + 1) := le_max_left _ _
    calc
      |partialSum f y| ≤ B₀ := hle
      _ ≤ max B₀ (c + 1) := hB
      _ = max B₀ (c + 1) * 1 := (mul_one _).symm
      _ ≤ max B₀ (c + 1) * (y * (1 + Real.log y) ^ k) :=
        mul_le_mul_of_nonneg_left h1 (le_trans hB₀ hB)
      _ = max B₀ (c + 1) * y * (1 + Real.log y) ^ k := by ring
  · push Not at hyM
    have hyM' : M' ≤ y := (le_max_left _ _).trans hyM.le
    have hye : Real.exp 1 < y := hM_ge.trans_lt hyM
    have hlog_pos : 0 < Real.log y := by
      have : 1 < Real.log y := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hye
      linarith
    have hy0 : 0 < y := by linarith
    have hylog_pos : 0 < y * (Real.log y) ^ k := mul_pos hy0 (pow_pos hlog_pos k)
    have hdist : |partialSum f y / (y * (Real.log y) ^ k) - c| < 1 := by
      simpa [Real.dist_eq] using hM' y hyM'
    have habs_div : |partialSum f y / (y * (Real.log y) ^ k)| ≤ c + 1 := by
      have h1 := abs_sub_abs_le_abs_sub (partialSum f y / (y * (Real.log y) ^ k)) c
      rw [abs_of_pos hf.1] at h1
      linarith
    rw [abs_div, abs_of_pos hylog_pos, div_le_iff₀ hylog_pos] at habs_div
    have hpow_le : (Real.log y) ^ k ≤ (1 + Real.log y) ^ k :=
      pow_le_pow_left₀ hlog_pos.le (by linarith) k
    calc
      |partialSum f y| ≤ (c + 1) * (y * (Real.log y) ^ k) := habs_div
      _ ≤ max B₀ (c + 1) * (y * (1 + Real.log y) ^ k) := by
        refine mul_le_mul (le_max_right _ _)
          (mul_le_mul_of_nonneg_left hpow_le hy0.le) hylog_pos.le
          (le_trans hB₀ (le_max_left _ _))
      _ = max B₀ (c + 1) * y * (1 + Real.log y) ^ k := by ring

/-- Euler-tail Dirichlet convolution theorem (by dominated convergence):
if `partialSum f x ~ c * x * (log x)^k` (`c > 0`), `∑ |g n| / n < ∞`, and
`G(1) = ∑_{n ≥ 1} g n / n > 0`, then
`partialSum (dirichletConv f g) x ~ (c * G(1)) * x * (log x)^k`. -/
theorem hasLogPowerAsymptotic_dirichletConv_tail
    {f g : ℕ → ℝ} {k : ℕ} {c : ℝ}
    (hf : HasLogPowerAsymptotic (partialSum f) k c)
    (hg_abs : Summable (fun n : ℕ => |g n| / (n : ℝ)))
    (hg_pos : 0 < ∑' n : ℕ, if 1 ≤ n then g n / (n : ℝ) else 0) :
    HasLogPowerAsymptotic (partialSum (dirichletConv f g)) k
      (c * ∑' n : ℕ, if 1 ≤ n then g n / (n : ℝ) else 0) := by
  refine ⟨mul_pos hf.1 hg_pos, ?_⟩
  obtain ⟨B, hB_nonneg, hB⟩ := exists_bound_of_hasLogPowerAsymptotic hf
  -- Define the `ℕ`-indexed summand `F x n`.
  let F : ℝ → ℕ → ℝ := fun x n =>
    if 1 ≤ n ∧ n ≤ ⌊x⌋₊ then
      g n * partialSum f (x / (n : ℝ)) / (x * (Real.log x) ^ k)
    else 0
  let L : ℕ → ℝ := fun n => if 1 ≤ n then c * (g n / (n : ℝ)) else 0
  let bound : ℕ → ℝ := fun n => (B * (2 : ℝ) ^ k) * (|g n| / (n : ℝ))
  have hbound_sum : Summable bound := hg_abs.mul_left (B * (2 : ℝ) ^ k)
  -- Pointwise convergence `F x n → L n` as `x → ∞`.
  have hpt : ∀ n : ℕ, Tendsto (fun x : ℝ => F x n) atTop (𝓝 (L n)) := by
    intro n
    by_cases hn : 1 ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hdiv : Tendsto (fun x : ℝ => x / (n : ℝ)) atTop atTop :=
        tendsto_id.atTop_div_const hn_pos
      have hf_comp :
          Tendsto (fun x : ℝ => partialSum f (x / (n : ℝ)) /
              ((x / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k))
            atTop (𝓝 c) := hf.2.comp hdiv
      have hlog_ratio :
          Tendsto (fun x : ℝ => (Real.log (x / (n : ℝ)) / Real.log x) ^ k) atTop (𝓝 1) := by
        simpa [one_pow] using (tendsto_log_div_ratio hn_pos).pow k
      have hprod :
          Tendsto
            (fun x : ℝ =>
              (g n / (n : ℝ)) *
                (partialSum f (x / (n : ℝ)) /
                  ((x / (n : ℝ)) * (Real.log (x / (n : ℝ))) ^ k)) *
                (Real.log (x / (n : ℝ)) / Real.log x) ^ k)
            atTop (𝓝 ((g n / (n : ℝ)) * c * 1)) :=
        (tendsto_const_nhds.mul hf_comp).mul hlog_ratio
      have hlim : (g n / (n : ℝ)) * c * 1 = L n := by
        simp only [L, hn, ↓reduceIte]
        ring
      rw [hlim] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (max (2 * (n : ℝ)) (Real.exp 1))] with x hx
      have hx2n : 2 * (n : ℝ) < x := (le_max_left _ _).trans_lt hx
      have hxe : Real.exp 1 < x := (le_max_right _ _).trans_lt hx
      have hx0 : 0 < x := by linarith
      have hnfloor : n ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
      have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])).ne'
      have hxn1 : 1 < x / (n : ℝ) := by
        rw [one_lt_div hn_pos]
        linarith
      have hlogxn : Real.log (x / (n : ℝ)) ≠ 0 := (Real.log_pos hxn1).ne'
      simp only [F, hn, hnfloor, and_self, ↓reduceIte, div_pow]
      field_simp
    · have hzero : ∀ x : ℝ, F x n = 0 := fun x => by simp [F, hn]
      have hLzero : L n = 0 := by simp [L, hn]
      simp only [hzero, hLzero]
      exact tendsto_const_nhds
  -- Uniform domination for `x ≥ exp 1`.
  have hdom : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, ‖F x n‖ ≤ bound n := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx n
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hx
    have hlog_pos : 0 < Real.log x := by linarith
    have hden_pos : 0 < x * (Real.log x) ^ k := mul_pos hx0 (pow_pos hlog_pos k)
    rw [Real.norm_eq_abs]
    by_cases hcond : 1 ≤ n ∧ n ≤ ⌊x⌋₊
    · simp only [F, hcond, and_self, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hcond.2).trans (Nat.floor_le hx0.le)
      have hxn1 : 1 ≤ x / (n : ℝ) := (one_le_div hn_pos).mpr hn_le_x
      have hxn_le_x : x / (n : ℝ) ≤ x :=
        div_le_self hx0.le (by exact_mod_cast hcond.1)
      have hlog_le : 1 + Real.log (x / (n : ℝ)) ≤ 2 * Real.log x := by
        have := Real.log_le_log (lt_of_lt_of_le zero_lt_one hxn1) hxn_le_x
        linarith
      have hpow_le : (1 + Real.log (x / (n : ℝ))) ^ k ≤ (2 : ℝ) ^ k * (Real.log x) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hxn1]) hlog_le k
      have hfB := hB (x / (n : ℝ)) hxn1
      rw [abs_div, abs_mul, abs_of_pos hden_pos]
      have hnum :
          |g n| * |partialSum f (x / (n : ℝ))| ≤
            |g n| * (B * (x / (n : ℝ)) * ((2 : ℝ) ^ k * (Real.log x) ^ k)) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact hfB.trans (mul_le_mul_of_nonneg_left hpow_le
          (mul_nonneg hB_nonneg (div_nonneg hx0.le hn_pos.le)))
      have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
      have hsimp :
          |g n| * (B * (x / (n : ℝ)) * ((2 : ℝ) ^ k * (Real.log x) ^ k)) /
              (x * (Real.log x) ^ k) =
            bound n := by
        dsimp [bound]
        have hx_ne : x ≠ 0 := hx0.ne'
        have hl_ne : (Real.log x) ^ k ≠ 0 := (pow_pos hlog_pos k).ne'
        field_simp
      exact hdiv.trans_eq hsimp
    · simp only [F, hcond, ↓reduceIte, abs_zero]
      exact mul_nonneg (mul_nonneg hB_nonneg (by positivity))
        (div_nonneg (abs_nonneg _) (Nat.cast_nonneg n))
  -- Apply dominated convergence!
  have htsum := tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
  have hlim_eq : (∑' n : ℕ, L n) = c * ∑' n : ℕ, if 1 ≤ n then g n / (n : ℝ) else 0 := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    simp only [L]
    split_ifs <;> ring
  rw [hlim_eq] at htsum
  refine htsum.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx0 : 0 ≤ x := (Real.exp_pos 1).le.trans hx
  rw [partialSum_dirichletConv f g hx0, Finset.sum_div]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    simp only [F, hn, and_self, ↓reduceIte]
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp [F, hn]

/-! ## 5. Application to `D_sum G S` -/

/-- If the squarefree conductor weight `w_G` factors (on `n ≥ 1`) as the Dirichlet convolution
of `τ(G)` nonnegative linear-asymptotic functions (e.g., Dedekind ideal-counting functions
for the cyclotomic subfields `ℚ(ζ_{|C|})`, `C ∈ cyclicSubgroups G`) with an absolutely
convergent Euler-tail correction `g` having positive `G(1)`, then `D_sum G S` automatically
satisfies `HasLogPowerAsymptotic (D_sum G S) (tau G - 1) c`. -/
theorem hasLogPowerAsymptotic_D_sum_of_factorization
    {G : Type*} [Group G] [Fintype G] [Nontrivial G]
    (S : PrimeSet)
    (a : Subgroup G → ℕ → ℝ)
    (κ : Subgroup G → ℝ)
    (g : ℕ → ℝ)
    (ha_nonneg : ∀ C ∈ cyclicSubgroups G, ∀ n, 0 ≤ a C n)
    (ha_asymp : ∀ C ∈ cyclicSubgroups G, HasLogPowerAsymptotic (partialSum (a C)) 0 (κ C))
    (hg_abs : Summable (fun n : ℕ => |g n| / (n : ℝ)))
    (hg_pos : 0 < ∑' n : ℕ, if 1 ≤ n then g n / (n : ℝ) else 0)
    (hfactor : ∀ n : ℕ, 1 ≤ n →
      sqfreeMult (fun q => (localWeight G S q : ℝ)) n =
        dirichletConv (listDirichletConv ((cyclicSubgroups G).toList.map a)) g n) :
    HasLogPowerAsymptotic (D_sum G S) (tau G - 1)
      (((∏ C ∈ cyclicSubgroups G, κ C) / (Nat.factorial (tau G - 1) : ℝ)) *
        ∑' n : ℕ, if 1 ≤ n then g n / (n : ℝ) else 0) := by
  let L := (cyclicSubgroups G).toList
  have hL_len : L.length = tau G := by
    simp [L, tau]
  have hL_ne : L ≠ [] := by
    intro h
    have h0 : tau G = 0 := by rw [← hL_len, h]; rfl
    exact (tau_pos G).ne' h0
  have hmain := hasLogPowerAsymptotic_listDirichletConv (L.map a) (L.map κ)
    (by simp [hL_ne])
    (by simp)
    (fun i hi => by
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      exact ha_nonneg L[i] (Finset.mem_toList.mp (List.getElem_mem hi')))
    (fun i hi => by
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      exact ha_asymp L[i] (Finset.mem_toList.mp (List.getElem_mem hi')))
  have hprod_eq : (L.map κ).prod = ∏ C ∈ cyclicSubgroups G, κ C := by
    simp [L]
  have hlen_eq : (L.map a).length = tau G := by
    rw [List.length_map, hL_len]
  rw [hlen_eq, hprod_eq] at hmain
  have htail := hasLogPowerAsymptotic_dirichletConv_tail hmain hg_abs hg_pos
  have hD_eq : D_sum G S = partialSum (dirichletConv (listDirichletConv (L.map a)) g) := by
    ext x
    unfold D_sum partialSum
    refine Finset.sum_congr rfl fun n hn => ?_
    exact hfactor n (Finset.mem_Icc.mp hn).1
  rw [hD_eq]
  exact htail

end ECPoints.Conductor

#print axioms ECPoints.Conductor.partialSum_dirichletConv
#print axioms ECPoints.Conductor.harmonic_log_pow_asymptotic
#print axioms ECPoints.Conductor.sum_div_mul_log_pow_asymptotic
#print axioms ECPoints.Conductor.hasLogPowerAsymptotic_dirichletConv_linear
#print axioms ECPoints.Conductor.hasLogPowerAsymptotic_listDirichletConv
#print axioms ECPoints.Conductor.hasLogPowerAsymptotic_dirichletConv_tail
#print axioms ECPoints.Conductor.hasLogPowerAsymptotic_D_sum_of_factorization
