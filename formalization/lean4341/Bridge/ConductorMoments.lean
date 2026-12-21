import Bridge.ConductorCuts

/-!
# Second-moment concentration, tightness drift, and dyadic bad-field tails

Builds directly on `Bridge.ConductorDivisibility` and `Bridge.ConductorCuts` to formalize
three core analytic tools from `abelian.tex`:

1. **Weighted variance & Chebyshev concentration (`weightedVar`, `eventProb_chebyshev_target`):**
   Exact linearity and second-moment expansion for weighted prime-divisor counts
   `primeCountStat P a m = ∑_{p ∈ P prime, p ∣ m} a p`.
2. **Central- and full-range concentration (`abelian.tex` `eq:abelian-counts`, `#L184-L210`):**
   - `primeCountStat_mean_asymptotic`: `|E[N_X] - μ_X| ≤ ε * μ_X` on `[T, X^{1/T}]`.
   - `primeCountStat_var_le`: `Var[N_X] ≤ B * (1 + ε) * μ_X + 4 * ε * μ_X²`.
   - `primeCountStat_central_tendsto_in_prob` & `primeCountStat_full_tendsto_in_prob`:
     if `μ_X / T → γ`, then `N_X / T → γ` in probability under the weighted conductor law,
     both on `[T, X^{1/T}]` and on all primes `≤ X` (absorbing extremes via
     `weightedExp_extreme_primes_le`).
3. **Tightness affine-drift contraction (`abelian.tex` `#L415-L417`, `#L480-L516`):**
   - `abelian_initial_cut_ratio_lt`: `(1/20 + 2/(p² - 1)) / (1 - 1/20) < 2/5` for odd `p ≥ 3`.
   - `abelian_drift_exponent_neg`: `(2/5) * log 2 - 3/10 < 0`.
   - `affine_drift_iteration` & `abelian_tightness_bound`: exact `40/3` fixed-point contraction
     giving `x_n ≤ exp(((2/5) log 2 - 3/10) L_*) + 40/3 ≤ 43/3`.
4. **Dyadic bad-field tail sum (`abelian.tex` `#L280-L291`):**
   - `dyadic_bad_field_sum_tendsto_zero`: `∑' j, (2^j * Y₀(X))^(-α) → 0` for `α > 0` and
     `Y₀(X) → ∞`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology
open scoped BigOperators Classical

/-! ## 1. Weighted expectation algebra, variance, and Chebyshev inequality -/

section VarianceAndChebyshev

variable (G : Type*) [Group G] [Fintype G]

/-- Weighted variance under the squarefree conductor law on `[1, X]`. -/
def weightedVar (S : PrimeSet) (X : ℝ) (f : ℕ → ℝ) : ℝ :=
  weightedExp G S X (fun m => (f m - weightedExp G S X f) ^ 2)

lemma weightedExp_nonneg (S : PrimeSet) (X : ℝ) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    0 ≤ weightedExp G S X f :=
  div_nonneg (Finset.sum_nonneg fun m _ => mul_nonneg (conductorWeight_nonneg G S m) (hf m))
    (D_sum_nonneg G S X)

lemma weightedExp_const (S : PrimeSet) {X : ℝ} (hDX : 0 < D_sum G S X) (c : ℝ) :
    weightedExp G S X (fun _ => c) = c := by
  unfold weightedExp D_sum
  rw [← Finset.sum_mul]
  exact mul_div_cancel_left₀ c hDX.ne'

lemma weightedExp_add (S : PrimeSet) (X : ℝ) (f g : ℕ → ℝ) :
    weightedExp G S X (fun m => f m + g m) = weightedExp G S X f + weightedExp G S X g := by
  unfold weightedExp
  simp_rw [mul_add, Finset.sum_add_distrib, add_div]

lemma weightedExp_sub (S : PrimeSet) (X : ℝ) (f g : ℕ → ℝ) :
    weightedExp G S X (fun m => f m - g m) = weightedExp G S X f - weightedExp G S X g := by
  unfold weightedExp
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]

lemma weightedExp_mul_const (S : PrimeSet) (X : ℝ) (c : ℝ) (f : ℕ → ℝ) :
    weightedExp G S X (fun m => c * f m) = c * weightedExp G S X f := by
  unfold weightedExp
  have h : ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, conductorWeight G S m * (c * f m) =
      c * ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, conductorWeight G S m * f m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [h, mul_div_assoc]

lemma weightedExp_mono (S : PrimeSet) (X : ℝ) {f g : ℕ → ℝ} (hfg : ∀ m, f m ≤ g m) :
    weightedExp G S X f ≤ weightedExp G S X g := by
  unfold weightedExp
  refine div_le_div_of_nonneg_right ?_ (D_sum_nonneg G S X)
  refine Finset.sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_left (hfg m) (conductorWeight_nonneg G S m)

/-- Standard variance identity `Var[f] = E[f²] - E[f]²`. -/
theorem weightedVar_eq_sub_sq (S : PrimeSet) {X : ℝ} (hDX : 0 < D_sum G S X) (f : ℕ → ℝ) :
    weightedVar G S X f =
      weightedExp G S X (fun m => (f m) ^ 2) - (weightedExp G S X f) ^ 2 := by
  let μ := weightedExp G S X f
  have hexp : (fun m => (f m - μ) ^ 2) = (fun m => (f m) ^ 2 - (2 * μ) * f m + μ ^ 2) := by
    funext m; ring
  unfold weightedVar
  change weightedExp G S X (fun m => (f m - μ) ^ 2) = _
  rw [hexp, weightedExp_add, weightedExp_sub, weightedExp_mul_const, weightedExp_const G S hDX]
  dsimp only [μ]
  ring

/-- Chebyshev inequality around an arbitrary target `μ`:
`P(|f - μ| ≥ t) ≤ (Var[f] + (E[f] - μ)²) / t²`. -/
theorem eventProb_chebyshev_target (S : PrimeSet) {X : ℝ} (hDX : 0 < D_sum G S X)
    (f : ℕ → ℝ) (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    eventProb G S X (fun m => t ≤ |f m - μ|) ≤
      (weightedVar G S X f + (weightedExp G S X f - μ) ^ 2) / t ^ 2 := by
  have hmono : eventProb G S X (fun m => t ≤ |f m - μ|) ≤
      eventProb G S X (fun m => t ^ 2 ≤ (f m - μ) ^ 2) := by
    refine eventProb_mono G S X fun m hm => ?_
    calc t ^ 2 ≤ |f m - μ| ^ 2 := pow_le_pow_left₀ ht.le hm 2
      _ = (f m - μ) ^ 2 := sq_abs _
  have hmark := eventProb_markov G S X (f := fun m => (f m - μ) ^ 2)
    (fun m => sq_nonneg _) (pow_pos ht 2)
  have hbias : weightedExp G S X (fun m => (f m - μ) ^ 2) =
      weightedVar G S X f + (weightedExp G S X f - μ) ^ 2 := by
    have hexp : (fun m => (f m - μ) ^ 2) = (fun m => (f m) ^ 2 - (2 * μ) * f m + μ ^ 2) := by
      funext m; ring
    rw [hexp, weightedExp_add, weightedExp_sub, weightedExp_mul_const, weightedExp_const G S hDX,
        weightedVar_eq_sub_sq G S hDX f]
    ring
  rw [hbias] at hmark
  exact hmono.trans hmark

/-- Union bound for two events under `eventProb`. -/
lemma eventProb_or_le (S : PrimeSet) (X : ℝ) (P Q : ℕ → Prop) :
    eventProb G S X (fun m => P m ∨ Q m) ≤ eventProb G S X P + eventProb G S X Q := by
  unfold eventProb
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (D_sum_nonneg G S X)
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hw := conductorWeight_nonneg G S m
  by_cases hp : P m <;> by_cases hq : Q m <;> simp [hp, hq]
  linarith

end VarianceAndChebyshev

/-! ## 2. First and second moments of weighted prime-divisor counts -/

section PrimeCountMoments

variable (G : Type*) [Group G] [Fintype G]

/-- Weighted count of prime divisors of `m` belonging to `P`:
`primeCountStat P a m = ∑_{p ∈ P prime, p ∣ m} a p`. -/
def primeCountStat (P : Finset ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ P.filter Nat.Prime, if p ∣ m then a p else 0

lemma primeCountStat_nonneg (P : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (m : ℕ) :
    0 ≤ primeCountStat P a m :=
  Finset.sum_nonneg fun p _ => by split_ifs <;> [exact ha p; exact le_rfl]

/-- Exact first moment: `E[∑_{p ∈ P, p ∣ m} a p] = ∑_{p ∈ P prime} a p * divProb G S X p`. -/
theorem weightedExp_primeCountStat (S : PrimeSet) (X : ℝ) (P : Finset ℕ) (a : ℕ → ℝ) :
    weightedExp G S X (primeCountStat P a) =
      ∑ p ∈ P.filter Nat.Prime, a p * divProb G S X p := by
  unfold weightedExp primeCountStat divProb D_div_sum
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hterm : ∀ m ∈ Finset.Icc 1 ⌊X⌋₊,
      conductorWeight G S m * (if p ∣ m then a p else 0) =
        if p ∣ m then a p * conductorWeight G S m else 0 := by
    intro m _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]

/-- Exact second moment expansion:
`E[(∑_{p ∈ P, p ∣ m} a p)²] = ∑_p (a p)² P(p ∣ m) + ∑_{p ≠ q} a p * a q * P(p * q ∣ m)`. -/
theorem weightedExp_primeCountStat_sq (S : PrimeSet) (X : ℝ) (P : Finset ℕ) (a : ℕ → ℝ) :
    weightedExp G S X (fun m => (primeCountStat P a m) ^ 2) =
      (∑ p ∈ P.filter Nat.Prime, (a p) ^ 2 * divProb G S X p) +
      (∑ p ∈ P.filter Nat.Prime, ∑ q ∈ (P.filter Nat.Prime).erase p,
        a p * a q * divProb G S X (p * q)) := by
  let Pf := P.filter Nat.Prime
  unfold weightedExp divProb D_div_sum
  simp_rw [← mul_div_assoc, ← Finset.sum_div, ← add_div]
  congr 1
  -- Expand `(primeCountStat P a m)^2 = ∑_{p ∈ Pf} ∑_{q ∈ Pf} (if p ∣ m then a p else 0) * (if q ∣ m then a q else 0)`.
  have hsq : ∀ m ∈ Finset.Icc 1 ⌊X⌋₊,
      conductorWeight G S m * (primeCountStat P a m) ^ 2 =
        (∑ p ∈ Pf, if p ∣ m then (a p) ^ 2 * conductorWeight G S m else 0) +
        (∑ p ∈ Pf, ∑ q ∈ Pf.erase p, if p * q ∣ m then a p * a q * conductorWeight G S m else 0) := by
    intro m _
    unfold primeCountStat
    change conductorWeight G S m * (∑ p ∈ Pf, if p ∣ m then a p else 0) ^ 2 = _
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    have hsplit : ∀ p ∈ Pf,
        conductorWeight G S m * ∑ q ∈ Pf, (if p ∣ m then a p else 0) * (if q ∣ m then a q else 0) =
          (if p ∣ m then (a p) ^ 2 * conductorWeight G S m else 0) +
          ∑ q ∈ Pf.erase p, if p * q ∣ m then a p * a q * conductorWeight G S m else 0 := by
      intro p hp
      rw [Finset.mul_sum, ← Finset.add_sum_erase Pf _ hp]
      congr 1
      · split_ifs <;> ring
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).mpr hne.symm
        have hdvd_iff : p * q ∣ m ↔ p ∣ m ∧ q ∣ m :=
          ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
           fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
        by_cases hpm : p ∣ m <;> by_cases hqm : q ∣ m
        · have hpqm : p * q ∣ m := hdvd_iff.mpr ⟨hpm, hqm⟩
          simp only [hpm, hqm, hpqm, ↓reduceIte]; ring
        · have hnpqm : ¬ p * q ∣ m := fun h => hqm (hdvd_iff.mp h).2
          simp only [hpm, hqm, hnpqm, ↓reduceIte, mul_zero]
        · have hnpqm : ¬ p * q ∣ m := fun h => hpm (hdvd_iff.mp h).1
          simp only [hpm, hqm, hnpqm, ↓reduceIte]; ring
        · have hnpqm : ¬ p * q ∣ m := fun h => hpm (hdvd_iff.mp h).1
          simp only [hpm, hqm, hnpqm, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]

end PrimeCountMoments

/-! ## 3. Central- and full-range concentration (`abelian.tex` `eq:abelian-counts`) -/

section Concentration

variable (G : Type*) [Group G] [Fintype G] [Nontrivial G]

/-- Expected prime-reciprocal mass `μ(P, a) = ∑_{p ∈ P prime} a p * (w_G(p) / p)`. -/
def primeMeanModel (S : PrimeSet) (P : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P.filter Nat.Prime, a p * (conductorWeight G S p / (p : ℝ))

omit [Nontrivial G] in
lemma primeMeanModel_nonneg (S : PrimeSet) (P : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) :
    0 ≤ primeMeanModel G S P a :=
  Finset.sum_nonneg fun p _ => mul_nonneg (ha p)
    (div_nonneg (conductorWeight_nonneg G S p) (Nat.cast_nonneg p))

/-- **Central-range mean and variance bounds (`abelian.tex` `#L205-L209`):**
For any `ε > 0`, eventually as `X → ∞`, for EVERY subset `P` of primes in `[T, X^{1/T}]`
(`T = log log X`) and EVERY `a : ℕ → ℝ` with `0 ≤ a p ≤ B`:
1. `|E[primeCountStat P a] - μ(P, a)| ≤ ε * μ(P, a)`
2. `Var[primeCountStat P a] ≤ B * (1 + ε) * μ(P, a) + 3 * ε * μ(P, a)²`. -/
theorem primeCountStat_central_mean_var (S : PrimeSet) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let T := Real.log (Real.log X)
      ∀ (P : Finset ℕ) (a : ℕ → ℝ),
        (∀ p ∈ P.filter Nat.Prime, T ≤ (p : ℝ) ∧ (p : ℝ) ≤ X ^ (1 / T)) →
        (∀ p, 0 ≤ a p ∧ a p ≤ B) →
        |weightedExp G S X (primeCountStat P a) - primeMeanModel G S P a| ≤
          ε * primeMeanModel G S P a ∧
        weightedVar G S X (primeCountStat P a) ≤
          B * (1 + ε) * primeMeanModel G S P a + 3 * ε * (primeMeanModel G S P a) ^ 2 := by
  obtain ⟨c0, _, X₀, hc0, _, hX₀_e, hlo, _⟩ := exists_D_sum_envelope G S
  filter_upwards [eventually_ge_atTop X₀,
    divProb_prime_central_range G S hε,
    divProb_two_primes_central_range G S hε] with X hXX₀ h1p h2p
  intro T P a hPrange ha
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_e.trans hXX₀)
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_e.trans hXX₀)
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) (hX₀_e.trans hXX₀)
    rwa [Real.log_exp] at h
  have hDX_pos : 0 < D_sum G S X := by
    have h1 := hlo X hXX₀
    have hlogpow : 0 < (Real.log X) ^ (tau G - 1) := pow_pos (by linarith) _
    exact lt_of_lt_of_le (by positivity) h1
  let Pf := P.filter Nat.Prime
  let μ := primeMeanModel G S P a
  have hμ_nn : 0 ≤ μ := primeMeanModel_nonneg G S P (fun p => (ha p).1)
  -- Step 1: Mean bound.
  have hmean_diff :
      |weightedExp G S X (primeCountStat P a) - μ| ≤ ε * μ := by
    rw [weightedExp_primeCountStat G S X P a]
    unfold μ primeMeanModel
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    calc |∑ p ∈ Pf, (a p * divProb G S X p - a p * (conductorWeight G S p / (p : ℝ)))|
        ≤ ∑ p ∈ Pf, |a p * divProb G S X p - a p * (conductorWeight G S p / (p : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Pf, ε * (a p * (conductorWeight G S p / (p : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          obtain ⟨hlo_p, hhi_p⟩ := hPrange p hp
          have hbd := h1p ⟨p, hpp⟩ hlo_p hhi_p
          rw [← conductorWeight_prime G S ⟨p, hpp⟩] at hbd
          have hfac : a p * divProb G S X p - a p * (conductorWeight G S p / (p : ℝ)) =
              a p * (divProb G S X p - conductorWeight G S p / (p : ℝ)) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (ha p).1]
          calc a p * |divProb G S X p - conductorWeight G S p / (p : ℝ)|
              ≤ a p * (ε * (conductorWeight G S p / (p : ℝ))) :=
                mul_le_mul_of_nonneg_left hbd (ha p).1
            _ = ε * (a p * (conductorWeight G S p / (p : ℝ))) := by ring
  -- Step 2: Second-moment upper bound.
  have hdiag_le :
      ∑ p ∈ Pf, (a p) ^ 2 * divProb G S X p ≤ B * (1 + ε) * μ := by
    unfold μ primeMeanModel
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    obtain ⟨hlo_p, hhi_p⟩ := hPrange p hp
    have hbd := (abs_le.mp (h1p ⟨p, hpp⟩ hlo_p hhi_p)).2
    rw [← conductorWeight_prime G S ⟨p, hpp⟩] at hbd
    have hprob_hi : divProb G S X p ≤ (1 + ε) * (conductorWeight G S p / (p : ℝ)) := by linarith
    have ha_sq : (a p) ^ 2 ≤ B * a p := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (ha p).2 (ha p).1
    calc (a p) ^ 2 * divProb G S X p
        ≤ (B * a p) * ((1 + ε) * (conductorWeight G S p / (p : ℝ))) :=
          mul_le_mul ha_sq hprob_hi (divProb_nonneg G S X p) (mul_nonneg hB (ha p).1)
      _ = B * (1 + ε) * (a p * (conductorWeight G S p / (p : ℝ))) := by ring
  have hoff_le :
      ∑ p ∈ Pf, ∑ q ∈ Pf.erase p, a p * a q * divProb G S X (p * q) ≤ (1 + ε) * μ ^ 2 := by
    have hinner : ∀ p ∈ Pf,
        ∑ q ∈ Pf.erase p, a p * a q * divProb G S X (p * q) ≤
          ∑ q ∈ Pf, (1 + ε) * ((a p * (conductorWeight G S p / (p : ℝ))) *
            (a q * (conductorWeight G S q / (q : ℝ)))) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      obtain ⟨hlo_p, hhi_p⟩ := hPrange p hp
      calc ∑ q ∈ Pf.erase p, a p * a q * divProb G S X (p * q)
          ≤ ∑ q ∈ Pf.erase p,
              (1 + ε) * ((a p * (conductorWeight G S p / (p : ℝ))) *
                (a q * (conductorWeight G S q / (q : ℝ)))) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hne_val : q ≠ p := (Finset.mem_erase.mp hq).1
            have hqPf : q ∈ Pf := (Finset.mem_erase.mp hq).2
            have hqp : q.Prime := (Finset.mem_filter.mp hqPf).2
            obtain ⟨hlo_q, hhi_q⟩ := hPrange q hqPf
            have hne_p : (⟨p, hpp⟩ : Nat.Primes) ≠ ⟨q, hqp⟩ :=
              fun h => hne_val (congrArg Subtype.val h).symm
            have hbd := (abs_le.mp (h2p ⟨p, hpp⟩ ⟨q, hqp⟩ hne_p hlo_p hhi_p hlo_q hhi_q)).2
            have hprob_hi : divProb G S X (p * q) ≤
                (1 + ε) * ((conductorWeight G S p / (p : ℝ)) *
                  (conductorWeight G S q / (q : ℝ))) := by
              have hw1 := conductorWeight_prime G S ⟨p, hpp⟩
              have hw2 := conductorWeight_prime G S ⟨q, hqp⟩
              change conductorWeight G S p = (localWeight G S ⟨p, hpp⟩ : ℝ) at hw1
              change conductorWeight G S q = (localWeight G S ⟨q, hqp⟩ : ℝ) at hw2
              rw [hw1, hw2]
              have hcast : ((p * q : ℕ) : ℝ) = (p : ℝ) * (q : ℝ) := Nat.cast_mul p q
              rw [hcast] at hbd
              have hEq :
                  ((localWeight G S ⟨p, hpp⟩ : ℝ) * (localWeight G S ⟨q, hqp⟩ : ℝ)) /
                    ((p : ℝ) * (q : ℝ)) =
                  ((localWeight G S ⟨p, hpp⟩ : ℝ) / (p : ℝ)) *
                    ((localWeight G S ⟨q, hqp⟩ : ℝ) / (q : ℝ)) := by ring
              rw [hEq] at hbd
              linarith
            calc a p * a q * divProb G S X (p * q)
                ≤ a p * a q * ((1 + ε) * ((conductorWeight G S p / (p : ℝ)) *
                    (conductorWeight G S q / (q : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hprob_hi (mul_nonneg (ha p).1 (ha q).1)
              _ = (1 + ε) * ((a p * (conductorWeight G S p / (p : ℝ))) *
                    (a q * (conductorWeight G S q / (q : ℝ)))) := by ring
        _ ≤ ∑ q ∈ Pf, (1 + ε) * ((a p * (conductorWeight G S p / (p : ℝ))) *
              (a q * (conductorWeight G S q / (q : ℝ)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p Pf) fun q _ _ => by
              exact mul_nonneg (by linarith)
                (mul_nonneg (mul_nonneg (ha p).1 (div_nonneg (conductorWeight_nonneg G S p) (Nat.cast_nonneg p)))
                  (mul_nonneg (ha q).1 (div_nonneg (conductorWeight_nonneg G S q) (Nat.cast_nonneg q))))
    calc ∑ p ∈ Pf, ∑ q ∈ Pf.erase p, a p * a q * divProb G S X (p * q)
        ≤ ∑ p ∈ Pf, ∑ q ∈ Pf, (1 + ε) * ((a p * (conductorWeight G S p / (p : ℝ))) *
            (a q * (conductorWeight G S q / (q : ℝ)))) := Finset.sum_le_sum hinner
      _ = (1 + ε) * ∑ p ∈ Pf, ∑ q ∈ Pf, (a p * (conductorWeight G S p / (p : ℝ))) *
            (a q * (conductorWeight G S q / (q : ℝ))) := by
          simp_rw [← Finset.mul_sum]
      _ = (1 + ε) * μ ^ 2 := by
          congr 1
          unfold μ primeMeanModel
          rw [sq, Finset.sum_mul_sum]
  -- Step 3: Deduce variance bound from `E[N²] - E[N]²`.
  refine ⟨hmean_diff, ?_⟩
  rw [weightedVar_eq_sub_sq G S hDX_pos, weightedExp_primeCountStat_sq G S X P a]
  have hE_ge : (1 - ε) * μ ≤ weightedExp G S X (primeCountStat P a) := by
    have h := (abs_le.mp hmean_diff).1
    linarith
  have hE_sq_ge : (1 - 2 * ε) * μ ^ 2 ≤ (weightedExp G S X (primeCountStat P a)) ^ 2 := by
    by_cases hε1 : 1 ≤ ε
    · have hle0 : (1 - 2 * ε) * μ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg μ)
      exact hle0.trans (sq_nonneg _)
    · push Not at hε1
      have h1m_nn : 0 ≤ (1 - ε) * μ := mul_nonneg (by linarith) hμ_nn
      have hsq1 : ((1 - ε) * μ) ^ 2 ≤ (weightedExp G S X (primeCountStat P a)) ^ 2 :=
        pow_le_pow_left₀ h1m_nn hE_ge 2
      have hsq2 : (1 - 2 * ε) * μ ^ 2 ≤ ((1 - ε) * μ) ^ 2 := by
        nlinarith [sq_nonneg (ε * μ)]
      exact hsq2.trans hsq1
  linarith

/-- **Central-range concentration in probability (`abelian.tex` `eq:abelian-counts`):**
If `P_X` consists of primes in `[T, X^{1/T}]`, `0 ≤ a p ≤ B`, and `μ(P_X, a) / T → γ`,
then `primeCountStat (P_X X) a / T → γ` in probability under the weighted conductor law. -/
theorem primeCountStat_central_tendsto_in_prob (S : PrimeSet) (P : ℝ → Finset ℕ) (a : ℕ → ℝ)
    {B γ : ℝ} (hB : 0 ≤ B) (ha : ∀ p, 0 ≤ a p ∧ a p ≤ B)
    (hPrange : ∀ᶠ X : ℝ in atTop,
      let T := Real.log (Real.log X)
      ∀ p ∈ (P X).filter Nat.Prime, T ≤ (p : ℝ) ∧ (p : ℝ) ≤ X ^ (1 / T))
    (hmean : Tendsto (fun X : ℝ => primeMeanModel G S (P X) a / Real.log (Real.log X))
      atTop (𝓝 γ))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun X : ℝ =>
      eventProb G S X (fun m =>
        δ * Real.log (Real.log X) ≤
          |primeCountStat (P X) a m - γ * Real.log (Real.log X)|))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hγ_nn : 0 ≤ γ := by
    have hT_top : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    refine ge_of_tendsto hmean ?_
    filter_upwards [hT_top.eventually (eventually_gt_atTop (0 : ℝ))] with X hT
    exact div_nonneg (primeMeanModel_nonneg G S (P X) (fun p => (ha p).1)) hT.le
  -- Choose `ε > 0` small enough that `(3 * ε + 2 * ε²) * (γ + 1)² / δ² < η / 2`.
  let M : ℝ := (γ + 1) ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := min (1 / 2) (η * δ ^ 2 / (16 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_small : ε ≤ η * δ ^ 2 / (16 * M) := min_le_right _ _
  have hT_top : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨c0, _, X₀, hc0, _, hX₀_e, hlo, _⟩ := exists_D_sum_envelope G S
  have hEv_mean : ∀ᶠ X : ℝ in atTop,
      |primeMeanModel G S (P X) a / Real.log (Real.log X) - γ| < ε := by
    have h := hmean.eventually (Metric.ball_mem_nhds γ hε_pos)
    filter_upwards [h] with X hX
    simpa [Real.dist_eq] using Metric.mem_ball.mp hX
  let T_min : ℝ := max 1 (4 * B * (1 + ε) * (γ + 1) / (η * δ ^ 2))
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop X₀).and
      (hPrange.and
        ((primeCountStat_central_mean_var G S hB hε_pos).and
          (hEv_mean.and (hT_top.eventually (eventually_gt_atTop T_min))))))
  refine ⟨X₁, fun X hX => ?_⟩
  obtain ⟨hXX₀, hPrX, hmv, hμ_close, hT_big⟩ := hX₁ X hX
  let T := Real.log (Real.log X)
  have hT_gt1 : 1 < T := lt_of_le_of_lt (le_max_left _ _) hT_big
  have hT_pos : 0 < T := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_e.trans hXX₀)
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) (hX₀_e.trans hXX₀)
    rwa [Real.log_exp] at h
  have hDX_pos : 0 < D_sum G S X := by
    have h1 := hlo X hXX₀
    have hlogpow : 0 < (Real.log X) ^ (tau G - 1) := pow_pos (by linarith) _
    exact lt_of_lt_of_le (by positivity) h1
  obtain ⟨hmean_bd, hvar_bd⟩ := hmv (P X) a hPrX ha
  let μ := primeMeanModel G S (P X) a
  have hμ_nn : 0 ≤ μ := primeMeanModel_nonneg G S (P X) (fun p => (ha p).1)
  have hμ_le : μ ≤ (γ + 1) * T := by
    have h1 : μ / T - γ < ε := (abs_lt.mp hμ_close).2
    have h2 : μ / T ≤ γ + 1 := by linarith
    exact (div_le_iff₀ hT_pos).mp h2
  have hbias_diff : |weightedExp G S X (primeCountStat (P X) a) - γ * T| ≤
      ε * (γ + 2) * T := by
    have h1 : |μ - γ * T| ≤ ε * T := by
      have h := (abs_lt.mp hμ_close)
      have ha' : -(ε * T) ≤ μ - γ * T := by
        have := (lt_div_iff₀ hT_pos).mp (by linarith : γ - ε < μ / T); linarith
      have hb' : μ - γ * T ≤ ε * T := by
        have := (div_lt_iff₀ hT_pos).mp (by linarith : μ / T < γ + ε); linarith
      exact abs_le.mpr ⟨ha', hb'⟩
    have htri := abs_sub_le (weightedExp G S X (primeCountStat (P X) a)) μ (γ * T)
    have h2 : ε * μ ≤ ε * ((γ + 1) * T) := mul_le_mul_of_nonneg_left hμ_le hε_pos.le
    linarith [show ε * ((γ + 1) * T) + ε * T = ε * (γ + 2) * T by ring]
  have hcheb := eventProb_chebyshev_target G S hDX_pos (primeCountStat (P X) a) (γ * T)
    (mul_pos hδ hT_pos)
  have hvar_T : weightedVar G S X (primeCountStat (P X) a) ≤
      (B * (1 + ε) * (γ + 1)) * T + 3 * ε * (γ + 1) ^ 2 * T ^ 2 := by
    have h1 : B * (1 + ε) * μ ≤ B * (1 + ε) * ((γ + 1) * T) :=
      mul_le_mul_of_nonneg_left hμ_le (by positivity)
    have h2 : μ ^ 2 ≤ ((γ + 1) * T) ^ 2 := pow_le_pow_left₀ hμ_nn hμ_le 2
    have h3 : 3 * ε * μ ^ 2 ≤ 3 * ε * ((γ + 1) * T) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith [show B * (1 + ε) * ((γ + 1) * T) = B * (1 + ε) * (γ + 1) * T by ring,
              show 3 * ε * ((γ + 1) * T) ^ 2 = 3 * ε * (γ + 1) ^ 2 * T ^ 2 by ring]
  have hbias_sq : (weightedExp G S X (primeCountStat (P X) a) - γ * T) ^ 2 ≤
      ε ^ 2 * (γ + 2) ^ 2 * T ^ 2 := by
    have h1 : |weightedExp G S X (primeCountStat (P X) a) - γ * T| ^ 2 ≤
        (ε * (γ + 2) * T) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbias_diff 2
    rw [sq_abs] at h1
    linarith [show (ε * (γ + 2) * T) ^ 2 = ε ^ 2 * (γ + 2) ^ 2 * T ^ 2 by ring]
  -- Compare each piece with `η / 2 * (δ * T)^2`.
  have hterm1 : (B * (1 + ε) * (γ + 1)) * T / (δ * T) ^ 2 < η / 2 := by
    have hT_gt : 4 * B * (1 + ε) * (γ + 1) / (η * δ ^ 2) < T :=
      lt_of_le_of_lt (le_max_right _ _) hT_big
    have hden : 0 < η * δ ^ 2 := by positivity
    have hmul := (div_lt_iff₀ hden).mp hT_gt
    have hEq : (B * (1 + ε) * (γ + 1)) * T / (δ * T) ^ 2 =
        (B * (1 + ε) * (γ + 1)) / (δ ^ 2 * T) := by
      field_simp [hδ.ne', hT_pos.ne']
    rw [hEq, div_lt_iff₀ (by positivity : 0 < δ ^ 2 * T)]
    have hnn : 0 ≤ B * (1 + ε) * (γ + 1) := by positivity
    nlinarith
  have hterm2 : (3 * ε * (γ + 1) ^ 2 * T ^ 2 + ε ^ 2 * (γ + 2) ^ 2 * T ^ 2) / (δ * T) ^ 2 ≤
      η / 2 := by
    have hEq : (3 * ε * (γ + 1) ^ 2 * T ^ 2 + ε ^ 2 * (γ + 2) ^ 2 * T ^ 2) / (δ * T) ^ 2 =
        (3 * ε * (γ + 1) ^ 2 + ε ^ 2 * (γ + 2) ^ 2) / δ ^ 2 := by
      field_simp [hδ.ne', hT_pos.ne']
    rw [hEq, div_le_iff₀ (pow_pos hδ 2)]
    have hγ2 : (γ + 2) ^ 2 ≤ 4 * M := by dsimp only [M]; nlinarith
    have hγ1 : (γ + 1) ^ 2 ≤ M := by dsimp only [M]; linarith
    have hε_sq : ε ^ 2 ≤ ε := by nlinarith
    have hεM : 8 * ε * M ≤ η * δ ^ 2 / 2 := by
      have hpos : 0 < 16 * M := by positivity
      have h := (le_div_iff₀ hpos).mp hε_small
      linarith
    have h1 : 3 * ε * (γ + 1) ^ 2 ≤ 3 * ε * M := by nlinarith
    have h2 : ε ^ 2 * (γ + 2) ^ 2 ≤ 4 * ε * M := by nlinarith
    have hεM_nn : 0 ≤ ε * M := by positivity
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (eventProb_nonneg G S X _)]
  have hsplit_div :
      (weightedVar G S X (primeCountStat (P X) a) +
          (weightedExp G S X (primeCountStat (P X) a) - γ * T) ^ 2) / (δ * T) ^ 2 ≤
      ((B * (1 + ε) * (γ + 1)) * T) / (δ * T) ^ 2 +
        (3 * ε * (γ + 1) ^ 2 * T ^ 2 + ε ^ 2 * (γ + 2) ^ 2 * T ^ 2) / (δ * T) ^ 2 := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  linarith

/-- **Full-range concentration in probability (`abelian.tex` `eq:abelian-counts`):**
If `P_full X ⊆ Icc 1 ⌊X⌋₊` agrees with its central slice `P_central X` on `[T, X^{1/T}]`,
and `μ(P_central X, a) / T → γ`, then `primeCountStat (P_full X) a / T → γ` in probability! -/
theorem primeCountStat_full_tendsto_in_prob (S : PrimeSet)
    (P_full : ℝ → Finset ℕ) (a : ℕ → ℝ) {B γ : ℝ} (hB : 0 ≤ B)
    (ha : ∀ p, 0 ≤ a p ∧ a p ≤ B)
    (hPsub : ∀ᶠ X : ℝ in atTop, P_full X ⊆ Finset.Icc 1 ⌊X⌋₊)
    (hmean : Tendsto (fun X : ℝ =>
        let T := Real.log (Real.log X)
        primeMeanModel G S
          ((P_full X).filter (fun (p : ℕ) => T ≤ (p : ℝ) ∧ (p : ℝ) ≤ X ^ (1 / T))) a / T)
      atTop (𝓝 γ))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun X : ℝ =>
      eventProb G S X (fun m =>
        δ * Real.log (Real.log X) ≤
          |primeCountStat (P_full X) a m - γ * Real.log (Real.log X)|))
      atTop (𝓝 0) := by
  let P_cent : ℝ → Finset ℕ := fun X =>
    let T := Real.log (Real.log X)
    (P_full X).filter (fun (p : ℕ) => T ≤ (p : ℝ) ∧ (p : ℝ) ≤ X ^ (1 / T))
  have hcent_range : ∀ᶠ X : ℝ in atTop,
      let T := Real.log (Real.log X)
      ∀ p ∈ (P_cent X).filter Nat.Prime, T ≤ (p : ℝ) ∧ (p : ℝ) ≤ X ^ (1 / T) := by
    filter_upwards with X
    intro T p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hcent := primeCountStat_central_tendsto_in_prob G S P_cent a hB ha hcent_range hmean
    (δ := δ / 2) (by linarith)
  -- Bound the tail `|primeCountStat (P_full X) - primeCountStat (P_cent X)|` by `B * (# extreme primes)`.
  obtain ⟨C_ext, hC_ext, hext⟩ := weightedExp_extreme_primes_le G S
  have hT_top : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlogT_div_T : Tendsto (fun X : ℝ => (1 + Real.log (Real.log (Real.log X))) /
      Real.log (Real.log X)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun u : ℝ => (1 + Real.log u) / u) atTop (𝓝 0) := by
      have hlim : Tendsto (fun u : ℝ => 3 / Real.sqrt u) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop)
      refine squeeze_zero' ?_ ?_ hlim
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        exact div_nonneg (by linarith [Real.log_nonneg hu]) (by linarith)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu_pos : 0 < u := by linarith
        have hsq : Real.log u ≤ 2 * Real.sqrt u := by
          have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
          rw [Real.log_sqrt hu_pos.le] at h; linarith
        have h1sq : 1 ≤ Real.sqrt u := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
        have hnum : 1 + Real.log u ≤ 3 * Real.sqrt u := by linarith
        calc (1 + Real.log u) / u ≤ (3 * Real.sqrt u) / u :=
              div_le_div_of_nonneg_right hnum hu_pos.le
          _ = 3 / Real.sqrt u := by
              have hsq_eq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
              have hs_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
              field_simp [hs_ne]; linarith
    exact hsub.comp hT_top
  have htail_lim : Tendsto (fun X : ℝ =>
      (B * C_ext / (δ / 2)) *
        ((1 + Real.log (Real.log (Real.log X))) / Real.log (Real.log X)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := B * C_ext / (δ / 2))).mul hlogT_div_T
  have hsum_lim : Tendsto (fun X : ℝ =>
      eventProb G S X (fun m =>
        (δ / 2) * Real.log (Real.log X) ≤
          |primeCountStat (P_cent X) a m - γ * Real.log (Real.log X)|) +
      (B * C_ext / (δ / 2)) *
        ((1 + Real.log (Real.log (Real.log X))) / Real.log (Real.log X)))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hcent.add htail_lim
  refine squeeze_zero' (Eventually.of_forall fun X => eventProb_nonneg G S X _) ?_ hsum_lim
  filter_upwards [hPsub, hext, hT_top.eventually (eventually_gt_atTop (0 : ℝ))] with X hPsubX hextX hT_pos
  let T := Real.log (Real.log X)
  let extCount : ℕ → ℝ := fun m =>
    ((m.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ))).card : ℝ)
  have hdiff_le : ∀ m : ℕ, 1 ≤ m →
      |primeCountStat (P_full X) a m - primeCountStat (P_cent X) a m| ≤ B * extCount m := by
    intro m hm1
    have hsplit : (P_full X).filter Nat.Prime =
        (P_cent X).filter Nat.Prime ∪
        ((P_full X).filter Nat.Prime).filter (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)) := by
      ext p
      simp only [P_cent, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ⟨hpP, hpp⟩
        by_cases h1 : T ≤ (p : ℝ) ∧ (p : ℝ) ≤ X ^ (1 / T)
        · exact Or.inl ⟨⟨hpP, h1⟩, hpp⟩
        · right
          refine ⟨⟨hpP, hpp⟩, ?_⟩
          by_cases hlo : (p : ℝ) < T
          · exact Or.inl hlo
          · exact Or.inr (lt_of_not_ge fun hle => h1 ⟨le_of_not_gt hlo, hle⟩)
      · rintro (⟨⟨hpP, _⟩, hpp⟩ | ⟨⟨hpP, hpp⟩, _⟩) <;> exact ⟨hpP, hpp⟩
    have hdisj : Disjoint ((P_cent X).filter Nat.Prime)
        (((P_full X).filter Nat.Prime).filter (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      rcases h2 with hlt | hgt <;> linarith
    have hsub_eq : primeCountStat (P_full X) a m - primeCountStat (P_cent X) a m =
        ∑ p ∈ ((P_full X).filter Nat.Prime).filter
          (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)),
          if p ∣ m then a p else 0 := by
      unfold primeCountStat
      conv_lhs => rw [hsplit, Finset.sum_union hdisj]
      ring
    rw [hsub_eq, abs_of_nonneg (Finset.sum_nonneg fun p _ => by split_ifs <;> [exact (ha p).1; exact le_rfl])]
    have hsub_ext :
        (((P_full X).filter Nat.Prime).filter
          (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ))).filter (fun p => p ∣ m) ⊆
        m.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ)) := by
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
      exact ⟨⟨hp.1.1.2, hp.2, (by omega : m ≠ 0)⟩, hp.1.2⟩
    rw [← Finset.sum_filter]
    calc ∑ p ∈ (((P_full X).filter Nat.Prime).filter
            (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ))).filter (fun p => p ∣ m), a p
        ≤ ∑ _p ∈ (((P_full X).filter Nat.Prime).filter
            (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ))).filter (fun p => p ∣ m), B :=
          Finset.sum_le_sum fun p _ => (ha p).2
      _ = ((((P_full X).filter Nat.Prime).filter
            (fun (p : ℕ) => (p : ℝ) < T ∨ X ^ (1 / T) < (p : ℝ))).filter (fun p => p ∣ m)).card * B := by
          simp
      _ ≤ extCount m * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          dsimp only [extCount]
          exact_mod_cast Finset.card_le_card hsub_ext
      _ = B * extCount m := mul_comm _ _
  have hmono_or :
      eventProb G S X (fun m => δ * T ≤ |primeCountStat (P_full X) a m - γ * T|) ≤
      eventProb G S X (fun m =>
        (δ / 2) * T ≤ |primeCountStat (P_cent X) a m - γ * T| ∨
        (δ / 2) * T ≤ B * extCount m) := by
    unfold eventProb
    refine div_le_div_of_nonneg_right ?_ (D_sum_nonneg G S X)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => conductorWeight_nonneg G S m
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    refine ⟨hm.1, ?_⟩
    by_contra hnot
    push Not at hnot
    have htri := abs_sub_le (primeCountStat (P_full X) a m) (primeCountStat (P_cent X) a m) (γ * T)
    have hdiff := hdiff_le m hm.1.1
    linarith
  have hmark : eventProb G S X (fun m => (δ / 2) * T ≤ B * extCount m) ≤
      (B * C_ext / (δ / 2)) * ((1 + Real.log T) / T) := by
    have h1 := eventProb_markov G S X (f := fun m => B * extCount m)
      (fun m => mul_nonneg hB (Nat.cast_nonneg _)) (mul_pos (by linarith : 0 < δ / 2) hT_pos)
    rw [weightedExp_mul_const] at h1
    calc eventProb G S X (fun m => (δ / 2) * T ≤ B * extCount m)
        ≤ (B * weightedExp G S X extCount) / ((δ / 2) * T) := h1
      _ ≤ (B * (C_ext * (1 + Real.log T))) / ((δ / 2) * T) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hextX hB) (by positivity)
      _ = (B * C_ext / (δ / 2)) * ((1 + Real.log T) / T) := by ring
  exact hmono_or.trans ((eventProb_or_le G S X _ _).trans (add_le_add le_rfl hmark))

end Concentration

/-! ## 4. Tightness affine-drift contraction (`abelian.tex` `#L415-L417`, `#L480-L516`) -/

section TightnessDrift

/-- Initial-cut arithmetic inequality (`abelian.tex` `#L416`):
for `η = 1 / 20` and any `p ≥ 3`, `(η + 2 / (p² - 1)) / (1 - η) < 2 / 5`. -/
theorem abelian_initial_cut_ratio_lt {p : ℕ} (hp : 3 ≤ p) :
    ((1 / 20 : ℝ) + 2 / ((p : ℝ) ^ 2 - 1)) / (1 - (1 / 20 : ℝ)) < 2 / 5 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp2 : (8 : ℝ) ≤ (p : ℝ) ^ 2 - 1 := by nlinarith
  have hdiv : 2 / ((p : ℝ) ^ 2 - 1) ≤ 2 / 8 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 - (1 / 20 : ℝ))]
  linarith

/-- Drift exponent negativity (`abelian.tex` `#L510-L513`):
`(2 / 5) * log 2 - 3 / 10 < 0`. -/
theorem abelian_drift_exponent_neg : (2 / 5 : ℝ) * Real.log 2 - 3 / 10 < 0 := by
  have h := Real.log_two_lt_d9
  linarith

/-- **Exact affine-drift contraction (`abelian.tex` `#L495-L513`):**
If `0 ≤ lam i ≤ 1`, `0 ≤ x 0`, and
`x (i + 1) ≤ (1 - (3 / 10) * lam i) * x i + 4 * lam i` for all `i < n`,
then `x n ≤ exp (-(3 / 10) * ∑_{i < n} lam i) * x 0 + 40 / 3`. -/
theorem affine_drift_iteration (x lam : ℕ → ℝ) (n : ℕ)
    (hx0 : 0 ≤ x 0)
    (hlam : ∀ i < n, 0 ≤ lam i ∧ lam i ≤ 1)
    (hstep : ∀ i < n, x (i + 1) ≤ (1 - (3 / 10 : ℝ) * lam i) * x i + 4 * lam i) :
    x n ≤ Real.exp (-(3 / 10 : ℝ) * ∑ i ∈ Finset.range n, lam i) * x 0 + 40 / 3 := by
  -- First prove the sharper product form with the exact fixed point `40 / 3`.
  have hprod : ∀ k ≤ n,
      x k ≤ (∏ i ∈ Finset.range k, (1 - (3 / 10 : ℝ) * lam i)) * x 0 +
        (40 / 3 : ℝ) * (1 - ∏ i ∈ Finset.range k, (1 - (3 / 10 : ℝ) * lam i)) := by
    intro k hk
    induction k with
    | zero =>
      simp
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hm_lt)
      have hs := hstep m hm_lt
      obtain ⟨hl0, hl1⟩ := hlam m hm_lt
      have hfac_nn : 0 ≤ 1 - (3 / 10 : ℝ) * lam m := by linarith
      rw [Finset.prod_range_succ]
      have h1 := mul_le_mul_of_nonneg_left ih' hfac_nn
      linarith
  have hprod_n := hprod n le_rfl
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range n, (1 - (3 / 10 : ℝ) * lam i) := by
    refine Finset.prod_nonneg fun i hi => ?_
    obtain ⟨_, hl1⟩ := hlam i (Finset.mem_range.mp hi)
    linarith
  have hprod_le_exp :
      ∏ i ∈ Finset.range n, (1 - (3 / 10 : ℝ) * lam i) ≤
        Real.exp (-(3 / 10 : ℝ) * ∑ i ∈ Finset.range n, lam i) := by
    rw [Finset.mul_sum, Real.exp_sum]
    have hle : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
        (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
              (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
          ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))
    refine hle _ _ _ (fun i hi => by linarith [(hlam i (Finset.mem_range.mp hi)).2]) fun i _ => ?_
    have h := Real.add_one_le_exp (-(3 / 10 : ℝ) * lam i)
    linarith
  have h1 : (∏ i ∈ Finset.range n, (1 - (3 / 10 : ℝ) * lam i)) * x 0 ≤
      Real.exp (-(3 / 10 : ℝ) * ∑ i ∈ Finset.range n, lam i) * x 0 :=
    mul_le_mul_of_nonneg_right hprod_le_exp hx0
  linarith

/-- **Uniform tightness bound (`abelian.tex` `#L509-L514`):**
Under the initial cut `x 0 ≤ 2 ^ ((2 / 5) * L_*)` (`L_* = ∑_{i < n} lam i`),
`x n ≤ exp (((2 / 5) * log 2 - 3 / 10) * L_*) + 40 / 3 ≤ 43 / 3`. -/
theorem abelian_tightness_bound (x lam : ℕ → ℝ) (n : ℕ)
    (hx0_nn : 0 ≤ x 0)
    (hlam : ∀ i < n, 0 ≤ lam i ∧ lam i ≤ 1)
    (hx0_hi : x 0 ≤ (2 : ℝ) ^ ((2 / 5 : ℝ) * ∑ i ∈ Finset.range n, lam i))
    (hstep : ∀ i < n, x (i + 1) ≤ (1 - (3 / 10 : ℝ) * lam i) * x i + 4 * lam i) :
    x n ≤ Real.exp (((2 / 5 : ℝ) * Real.log 2 - 3 / 10) * ∑ i ∈ Finset.range n, lam i) + 40 / 3 ∧
      x n ≤ 43 / 3 := by
  let L := ∑ i ∈ Finset.range n, lam i
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun i hi => (hlam i (Finset.mem_range.mp hi)).1
  have h1 := affine_drift_iteration x lam n hx0_nn hlam hstep
  have h2pow : (2 : ℝ) ^ ((2 / 5 : ℝ) * L) = Real.exp ((2 / 5 : ℝ) * Real.log 2 * L) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hprod :
      Real.exp (-(3 / 10 : ℝ) * L) * x 0 ≤
        Real.exp (((2 / 5 : ℝ) * Real.log 2 - 3 / 10) * L) := by
    calc Real.exp (-(3 / 10 : ℝ) * L) * x 0
        ≤ Real.exp (-(3 / 10 : ℝ) * L) * Real.exp ((2 / 5 : ℝ) * Real.log 2 * L) :=
          mul_le_mul_of_nonneg_left (h2pow ▸ hx0_hi) (Real.exp_pos _).le
      _ = Real.exp (-(3 / 10 : ℝ) * L + (2 / 5 : ℝ) * Real.log 2 * L) := (Real.exp_add _ _).symm
      _ = Real.exp (((2 / 5 : ℝ) * Real.log 2 - 3 / 10) * L) := by congr 1; ring
  have hexp_le1 : Real.exp (((2 / 5 : ℝ) * Real.log 2 - 3 / 10) * L) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg abelian_drift_exponent_neg.le hL_nn
  refine ⟨by linarith, by linarith⟩

end TightnessDrift

/-! ## 5. Dyadic bad-field tail sum (`abelian.tex` `#L280-L291`) -/

section DyadicTail

/-- **`abelian.tex` `#L285-L291` (dyadic bad-field probability tail):**
For any `α > 0` and any lower cutoff `Y₀(X) → ∞` (e.g. `Y₀(X) = exp((log X)^(η/3))`),
the dyadic sum `∑' j : ℕ, (2 ^ j * Y₀ X) ^ (-α)` is summable for `Y₀ X > 0` and tends to `0`. -/
theorem dyadic_bad_field_sum_tendsto_zero {α : ℝ} (hα : 0 < α) (Y₀ : ℝ → ℝ)
    (hY₀ : Tendsto Y₀ atTop atTop) :
    Tendsto (fun X : ℝ => ∑' j : ℕ, ((2 : ℝ) ^ j * Y₀ X) ^ (-α)) atTop (𝓝 0) := by
  let r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) (-α)
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow (by norm_num) hα
  have htsum_eq : ∀ X : ℝ, 0 < Y₀ X →
      (∑' j : ℕ, ((2 : ℝ) ^ j * Y₀ X) ^ (-α)) = (1 - r)⁻¹ * (Y₀ X) ^ (-α) := by
    intro X hX
    have hterm : ∀ j : ℕ, ((2 : ℝ) ^ j * Y₀ X) ^ (-α) = r ^ j * (Y₀ X) ^ (-α) := by
      intro j
      rw [Real.mul_rpow (by positivity) hX.le]
      congr 1
      dsimp only [r]
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    simp_rw [hterm]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
  have hrpow_zero : Tendsto (fun X : ℝ => (Y₀ X) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp hY₀
  have hlim : Tendsto (fun X : ℝ => (1 - r)⁻¹ * (Y₀ X) ^ (-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (1 - r)⁻¹)).mul hrpow_zero
  refine hlim.congr' ?_
  filter_upwards [hY₀.eventually (eventually_gt_atTop (0 : ℝ))] with X hX
  exact (htsum_eq X hX).symm

/-- Exact `abelian.tex` `#L280-L291` specialization: for `D_* > 0`, `0 < ε < 1 / (12 * D_*)`,
`0 ≤ δ ≤ 1 / (12 * D_*)`, `0 < η`, and cutoff `Y₀(X) = exp ((log X)^(η / 3))`,
the dyadic bad-field sum `∑' j, C * (2 ^ j * Y₀(X)) ^ (ε - 1 / (3 * D_*) + δ)` tends to `0`. -/
theorem dyadic_bad_field_abelian_params {D_star ε δ η C : ℝ}
    (hD : 0 < D_star) (hε : ε < 1 / (12 * D_star)) (hδ : δ ≤ 1 / (12 * D_star))
    (hη : 0 < η) :
    let α : ℝ := 1 / (3 * D_star) - ε - δ
    0 < α ∧
      Tendsto (fun X : ℝ =>
        ∑' j : ℕ, C * ((2 : ℝ) ^ j * Real.exp ((Real.log X) ^ (η / 3))) ^ (ε - 1 / (3 * D_star) + δ))
        atTop (𝓝 0) := by
  intro α
  have hα : 0 < α := by
    dsimp only [α]
    have h1 : 1 / (12 * D_star) + 1 / (12 * D_star) < 1 / (3 * D_star) := by
      have hpos : 0 < 12 * D_star := by positivity
      have h3 : 3 * D_star > 0 := by positivity
      have heq : 1 / (3 * D_star) = 4 / (12 * D_star) := by field_simp [hD.ne']; ring
      rw [heq]
      have hsum : 1 / (12 * D_star) + 1 / (12 * D_star) = 2 / (12 * D_star) := by ring
      rw [hsum]
      exact div_lt_div_of_pos_right (by norm_num) hpos
    linarith
  refine ⟨hα, ?_⟩
  have hY₀ : Tendsto (fun X : ℝ => Real.exp ((Real.log X) ^ (η / 3))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < η / 3)).comp Real.tendsto_log_atTop)
  have hbase := dyadic_bad_field_sum_tendsto_zero hα _ hY₀
  have hscaled : Tendsto (fun X : ℝ =>
      C * ∑' j : ℕ, ((2 : ℝ) ^ j * Real.exp ((Real.log X) ^ (η / 3))) ^ (-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hbase
  refine hscaled.congr fun X => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hexp : -α = ε - 1 / (3 * D_star) + δ := by dsimp only [α]; ring
  rw [hexp]

end DyadicTail

end ECPoints.Conductor

#print axioms ECPoints.Conductor.weightedVar_eq_sub_sq
#print axioms ECPoints.Conductor.eventProb_chebyshev_target
#print axioms ECPoints.Conductor.weightedExp_primeCountStat
#print axioms ECPoints.Conductor.weightedExp_primeCountStat_sq
#print axioms ECPoints.Conductor.primeCountStat_central_mean_var
#print axioms ECPoints.Conductor.primeCountStat_central_tendsto_in_prob
#print axioms ECPoints.Conductor.primeCountStat_full_tendsto_in_prob
#print axioms ECPoints.Conductor.abelian_initial_cut_ratio_lt
#print axioms ECPoints.Conductor.abelian_drift_exponent_neg
#print axioms ECPoints.Conductor.affine_drift_iteration
#print axioms ECPoints.Conductor.abelian_tightness_bound
#print axioms ECPoints.Conductor.dyadic_bad_field_sum_tendsto_zero
#print axioms ECPoints.Conductor.dyadic_bad_field_abelian_params
