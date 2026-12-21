import Bridge.ConductorMoments

/-!
# Dyadic bad-field exclusion and geometric interval error bounds

Formalizes the analytic bad-field and interval-error estimates of `abelian.tex`
(`#L172-L225`, `#L270-L329`) and `rankanalytic.tex` (`#L10-L53`, `#L112-L210`):

1. **Single-copy and two-copy `r^(-1/3)` divisibility bounds:**
   - `divProb_le_rpow_neg` & `divProb_le_rpow_neg_one_third`: single-copy `P(r ∣ m) ≪ r^(-θ)` for
     any `θ < 1`.
   - `weighted_pair_div_le_cauchy_schwarz`: finite Cauchy–Schwarz bound for ANY nonnegative
     weighted pair law `(Ω, w, m₀, m₁)`:
     `∑_{r ∣ m₀ * m₁} w ≤ ∑_{d ∣ r} √((∑_{d ∣ m₀} w) * (∑_{(r/d) ∣ m₁} w))`.
   - `two_copy_div_le_rpow_neg_one_third`: if both marginals are bounded by `divProb G S X`,
     then `∑_{r ∣ m₀ * m₁} w ≤ C * r^(-1/3)` uniformly in squarefree `r`.
2. **Full dyadic bad-field exclusion (`abelian.tex` `#L280-L291`, `rankanalytic.tex` `#L122-L148`):**
   - `dyadic_bad_field_sum_le_tsum`: given `disc U ≤ C_disc * (rad U)^D_*`, LOS dyadic counts
     `#{U : disc U ∈ [Y, 2Y)} ≤ C_bad * Y^(ε + δ)`, and support-divisibility bound `C_p * r^(-1/3)`,
     the sum of support probabilities over ALL bad fields with `disc U ≥ Y₀` is bounded by the
     convergent geometric dyadic tail `∑' j, C_tot * (2^j * Y₀)^(ε + δ - 1/(3 D_*))`.
   - `two_copy_bad_field_prob_tendsto_zero` & `single_copy_bad_field_prob_tendsto_zero`:
     total weight of histories supporting ANY bad field with `disc U ≥ Y₀(X)` tends to `0`
     (with explicit corollaries for `Y₀(X) = exp ((log X)^(η / 3))` and `exp ((log X)^(1 / 3))`).
3. **Concrete geometric interval partition & collision/omission bounds:**
   - `geomEnd`, `geomCount`, `geomInterval_pairwise_disjoint`, `geomInterval_bounds`,
     `geomInterval_omitted_tail_le`.
   - `geomInterval_collision_tendsto_zero` (for `[exp((log X)^η), X^(1/4)]`, `ρ = (log X)⁻²`) and
     `geomInterval_large_range_collision_tendsto_zero` (for `[X^δ, X^(1/3)]`, `ρ = (log X)⁻¹`).
4. **LOS interval endpoint, Fourier denominator, and prime-count error bounds:**
   - `los_small_bad_disc_ratio_tendsto_zero`: `(log (3 Δ))^2 / log H → 0` uniformly for
     `Δ ≤ exp ((log X)^(η / 3))` and `H ≥ exp ((log X)^η)`.
   - `los_endpoint_dominates_log_disc_pow`: `(log (C * X^(2 D_*)))^A / H → 0` uniformly for
     `H ≥ exp ((log X)^η)`.
   - `fourier_denom_absorbs_exp_error`:
     `D * p^(k * (T^2 + C_0)) * exp (-c_2 * (log X)^(η / 2)) * T^m → 0`.
   - `interval_higher_deg_and_support_errors_tendsto_zero`: both `√H / (H * ρ / log H)` and
     `(C_1 * log X) / (H * ρ / log H)` tend to `0` uniformly on `[exp((log X)^η), X]`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology
open scoped BigOperators Classical

/-! ## 1. Single-copy and two-copy `r^(-1/3)` bounds on weighted pair spaces -/

section PowerSavingDivisibility

variable (G : Type*) [Group G] [Fintype G] [Nontrivial G]

/-- Pure prime-product power-saving bound for a single copy: for any `θ < 1`, there exists `C > 0`
such that for every squarefree `r : ℕ`, `conductorWeight G S r / r ≤ C * r ^ (-θ)`. -/
theorem weight_div_le_rpow_neg (S : PrimeSet) {θ : ℝ} (hθ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, Squarefree r →
      conductorWeight G S r / (r : ℝ) ≤ C * (r : ℝ) ^ (-θ) := by
  let δ : ℝ := 1 - θ
  have hδ_pos : 0 < δ := sub_pos.mpr hθ
  let M_val : ℝ := (Fintype.card G : ℝ)
  have hM_pos : 0 < M_val := Nat.cast_pos.mpr Fintype.card_pos
  let Q : ℕ := ⌈M_val ^ (1 / δ)⌉₊ + 1
  let badPrimes : Finset ℕ := (Finset.range (Q + 1)).filter Nat.Prime
  let C : ℝ := ∏ _q ∈ badPrimes, max 1 M_val
  have hC_pos : 0 < C := Finset.prod_pos fun _ _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun r hr => ?_⟩
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr.ne_zero
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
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
    exact (conductorWeight_prime G S ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩).symm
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
  have hfactor :
      (conductorWeight G S r / (r : ℝ)) * (r : ℝ) ^ θ =
        ∏ q ∈ r.primeFactors, (conductorWeight G S q / (q : ℝ) ^ δ) := by
    rw [hw_prod, hr_prodR, ← Finset.prod_div_distrib, hrpow_prod _ θ (fun _ _ => Nat.cast_nonneg _),
        ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos
    have hexp : (q : ℝ) = (q : ℝ) ^ δ * (q : ℝ) ^ θ := by
      rw [← Real.rpow_add hq_pos]
      have h1 : δ + θ = 1 := by dsimp only [δ]; ring
      rw [h1, Real.rpow_one]
    have hqδ_ne : (q : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    have hqθ_ne : (q : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    calc conductorWeight G S q / (q : ℝ) * (q : ℝ) ^ θ
        = conductorWeight G S q / ((q : ℝ) ^ δ * (q : ℝ) ^ θ) * (q : ℝ) ^ θ := by rw [← hexp]
      _ = conductorWeight G S q / (q : ℝ) ^ δ := by field_simp [hqδ_ne, hqθ_ne]
  have hterm_le : ∀ q ∈ r.primeFactors,
      conductorWeight G S q / (q : ℝ) ^ δ ≤ if q ∈ badPrimes then max 1 M_val else 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hqp.pos
    have hw_le : conductorWeight G S q ≤ M_val := by
      have h1 := conductorWeight_prime G S ⟨q, hqp⟩
      change conductorWeight G S q = (localWeight G S ⟨q, hqp⟩ : ℝ) at h1
      rw [h1]
      have : localWeight G S ⟨q, hqp⟩ ≤ Fintype.card G :=
        (localWeight_le_card_sub_one G S ⟨q, hqp⟩).trans (Nat.sub_le _ _)
      dsimp only [M_val]
      exact_mod_cast this
    split_ifs with hbad
    · have hqδ_ge1 : 1 ≤ (q : ℝ) ^ δ := Real.one_le_rpow hq_ge1 hδ_pos.le
      calc conductorWeight G S q / (q : ℝ) ^ δ
          ≤ M_val / 1 := div_le_div₀ hM_pos.le hw_le zero_lt_one hqδ_ge1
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
      exact hw_le.trans hM_le_qδ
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
  have hprod_le : ∏ q ∈ r.primeFactors, (conductorWeight G S q / (q : ℝ) ^ δ) ≤ C := by
    calc ∏ q ∈ r.primeFactors, (conductorWeight G S q / (q : ℝ) ^ δ)
        ≤ ∏ q ∈ r.primeFactors, (if q ∈ badPrimes then max 1 M_val else 1) :=
          hle_prod _ _ _ (fun q _ => div_nonneg (conductorWeight_nonneg G S q) (by positivity)) hterm_le
      _ = ∏ _q ∈ r.primeFactors ∩ badPrimes, max 1 M_val := by
          rw [← Finset.prod_filter]
          exact Finset.prod_congr (by ext q; simp) fun _ _ => rfl
      _ ≤ ∏ _q ∈ badPrimes, max 1 M_val := by
          have hsub : r.primeFactors ∩ badPrimes ⊆ badPrimes := Finset.inter_subset_right
          rw [← Finset.prod_sdiff hsub]
          have h1 : 1 ≤ ∏ _q ∈ badPrimes \ (r.primeFactors ∩ badPrimes), max 1 M_val := by
            have h := hle_prod (badPrimes \ (r.primeFactors ∩ badPrimes))
              (fun _ => 1) (fun _ => max 1 M_val) (fun _ _ => zero_le_one)
              (fun _ _ => le_max_left _ _)
            simpa only [Finset.prod_const_one] using h
          have h2 : 0 ≤ ∏ _q ∈ r.primeFactors ∩ badPrimes, max 1 M_val :=
            Finset.prod_nonneg fun _ _ => by positivity
          nlinarith
  calc conductorWeight G S r / (r : ℝ)
      = ((conductorWeight G S r / (r : ℝ)) * (r : ℝ) ^ θ) * (r : ℝ) ^ (-θ) := by
        rw [mul_assoc, ← Real.rpow_add hr_posR, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ C * (r : ℝ) ^ (-θ) :=
        mul_le_mul_of_nonneg_right (hfactor ▸ hprod_le) (Real.rpow_pos_of_pos hr_posR _).le

/-- Single-copy power-saving divisibility bound (`elementary.tex` `#L146`, `rankanalytic.tex` `#L122`):
for any `θ < 1`, eventually as `X → ∞`, `divProb G S X r ≤ C * r ^ (-θ)` for all squarefree `r`. -/
theorem divProb_le_rpow_neg (S : PrimeSet) {θ : ℝ} (hθ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ r : ℕ, Squarefree r →
      divProb G S X r ≤ C * (r : ℝ) ^ (-θ) := by
  obtain ⟨C₁, hC₁, hdiv⟩ := divProb_le_const_mul G S
  obtain ⟨C₂, hC₂, hw⟩ := weight_div_le_rpow_neg G S hθ
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hdiv] with X hX r hr
  calc divProb G S X r
      ≤ C₁ * (conductorWeight G S r / (r : ℝ)) := hX r
    _ ≤ C₁ * (C₂ * (r : ℝ) ^ (-θ)) := mul_le_mul_of_nonneg_left (hw r hr) hC₁.le
    _ = (C₁ * C₂) * (r : ℝ) ^ (-θ) := by ring

/-- Single-copy `r^(-1/3)` specialization. -/
theorem divProb_le_rpow_neg_one_third (S : PrimeSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ r : ℕ, Squarefree r →
      divProb G S X r ≤ C * (r : ℝ) ^ (-(1 / 3 : ℝ)) :=
  divProb_le_rpow_neg G S (by norm_num)

omit [Group G] [Fintype G] [Nontrivial G] in
/-- **Finite Cauchy–Schwarz bound for two-copy divisibility (`abelian.tex` `#L274-L275`):**
For ANY finite weighted space `(Ω, w)` (`w ≥ 0`), ANY `m₀, m₁ : Ω → ℕ`, and ANY `r ≥ 1`,
`∑_{r ∣ m₀ * m₁} w ≤ ∑_{d ∣ r} √((∑_{d ∣ m₀} w) * (∑_{(r/d) ∣ m₁} w))`. -/
theorem weighted_pair_div_le_cauchy_schwarz {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ ω ∈ s, 0 ≤ w ω) (m₀ m₁ : Ω → ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ ω ∈ s.filter (fun ω => r ∣ m₀ ω * m₁ ω), w ω ≤
      ∑ d ∈ r.divisors,
        Real.sqrt ((∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω), w ω) *
          (∑ ω ∈ s.filter (fun ω => (r / d) ∣ m₁ ω), w ω)) := by
  -- Every `ω` with `r ∣ m₀ ω * m₁ ω` has `d := Nat.gcd r (m₀ ω) ∈ r.divisors` with `d ∣ m₀ ω`
  -- and `(r / d) ∣ m₁ ω`.
  have hsub : s.filter (fun ω => r ∣ m₀ ω * m₁ ω) ⊆
      r.divisors.biUnion (fun d => s.filter (fun ω => d ∣ m₀ ω ∧ (r / d) ∣ m₁ ω)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors] at hω ⊢
    let d := Nat.gcd r (m₀ ω)
    have hdr : d ∣ r := Nat.gcd_dvd_left r (m₀ ω)
    have hdm0 : d ∣ m₀ ω := Nat.gcd_dvd_right r (m₀ ω)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (m₀ ω) hr
    have hcop : Nat.Coprime (r / d) (m₀ ω / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hmul_dvd : d * (r / d) ∣ d * ((m₀ ω / d) * m₁ ω) := by
      rw [Nat.mul_div_cancel' hdr, ← mul_assoc, Nat.mul_div_cancel' hdm0]
      exact hω.2
    have hrd_dvd : (r / d) ∣ (m₀ ω / d) * m₁ ω := (Nat.mul_dvd_mul_iff_left hd_pos).mp hmul_dvd
    have hrd_m1 : (r / d) ∣ m₁ ω := hcop.dvd_of_dvd_mul_left hrd_dvd
    exact ⟨d, ⟨hdr, (by omega : r ≠ 0)⟩, hω.1, hdm0, hrd_m1⟩
  have hbi : ∀ (t : Finset ℕ) (f : ℕ → Finset Ω), (∀ d ∈ t, f d ⊆ s) →
      ∑ ω ∈ t.biUnion f, w ω ≤ ∑ d ∈ t, ∑ ω ∈ f d, w ω := by
    intro t f hf
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a u hau ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hau]
      have hui := Finset.sum_union_inter (s₁ := f a) (s₂ := u.biUnion f) (f := w)
      have hinter : 0 ≤ ∑ ω ∈ f a ∩ u.biUnion f, w ω :=
        Finset.sum_nonneg fun ω hω =>
          hw ω (hf a (Finset.mem_insert_self a u) (Finset.mem_inter.mp hω).1)
      have ih' := ih fun d hd => hf d (Finset.mem_insert_of_mem hd)
      linarith
  have hpair_cs : ∀ d ∈ r.divisors,
      ∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω ∧ (r / d) ∣ m₁ ω), w ω ≤
        Real.sqrt ((∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω), w ω) *
          (∑ ω ∈ s.filter (fun ω => (r / d) ∣ m₁ ω), w ω)) := by
    intro d _
    have h1 : ∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω ∧ (r / d) ∣ m₁ ω), w ω ≤
        ∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω), w ω :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun ω hω => by
          simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, hω.2.1⟩)
        (fun ω hω _ => hw ω (Finset.mem_filter.mp hω).1)
    have h2 : ∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω ∧ (r / d) ∣ m₁ ω), w ω ≤
        ∑ ω ∈ s.filter (fun ω => (r / d) ∣ m₁ ω), w ω :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun ω hω => by
          simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, hω.2.2⟩)
        (fun ω hω _ => hw ω (Finset.mem_filter.mp hω).1)
    have hnn : 0 ≤ ∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω ∧ (r / d) ∣ m₁ ω), w ω :=
      Finset.sum_nonneg fun ω hω => hw ω (Finset.mem_filter.mp hω).1
    have hsq : (∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω ∧ (r / d) ∣ m₁ ω), w ω) ^ 2 ≤
        (∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω), w ω) *
          (∑ ω ∈ s.filter (fun ω => (r / d) ∣ m₁ ω), w ω) := by
      rw [sq]
      exact mul_le_mul h1 h2 hnn (hnn.trans h1)
    calc ∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω ∧ (r / d) ∣ m₁ ω), w ω
        = Real.sqrt ((∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω ∧ (r / d) ∣ m₁ ω), w ω) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω), w ω) *
            (∑ ω ∈ s.filter (fun ω => (r / d) ∣ m₁ ω), w ω)) := Real.sqrt_le_sqrt hsq
  calc ∑ ω ∈ s.filter (fun ω => r ∣ m₀ ω * m₁ ω), w ω
      ≤ ∑ ω ∈ r.divisors.biUnion (fun d => s.filter (fun ω => d ∣ m₀ ω ∧ (r / d) ∣ m₁ ω)), w ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω hω _ => by
          obtain ⟨d, _, hωd⟩ := Finset.mem_biUnion.mp hω
          exact hw ω (Finset.mem_filter.mp hωd).1
    _ ≤ ∑ d ∈ r.divisors, ∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω ∧ (r / d) ∣ m₁ ω), w ω :=
        hbi r.divisors _ (fun _ _ => Finset.filter_subset _ _)
    _ ≤ ∑ d ∈ r.divisors,
          Real.sqrt ((∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω), w ω) *
            (∑ ω ∈ s.filter (fun ω => (r / d) ∣ m₁ ω), w ω)) :=
        Finset.sum_le_sum hpair_cs

/-- **Two-copy `r^(-1/3)` divisibility bound (`abelian.tex` `#L274-L276`, `rankanalytic.tex` `#L118-L121`):**
For ANY finite weighted pair space `(Ω, w, m₀, m₁)` whose two marginals are bounded by
`divProb G S X` (e.g. two independent copies conditioned on outside data, discarding mass as `0`),
the joint divisibility probability satisfies `∑_{r ∣ m₀ * m₁} w ≤ C * r^(-1/3)` uniformly in
squarefree `r`. -/
theorem two_copy_div_le_rpow_neg_one_third (S : PrimeSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (m₀ m₁ : Ω → ℕ),
        (∀ ω ∈ s, 0 ≤ w ω) →
        (∀ u : ℕ, ∑ ω ∈ s.filter (fun ω => u ∣ m₀ ω), w ω ≤ divProb G S X u) →
        (∀ v : ℕ, ∑ ω ∈ s.filter (fun ω => v ∣ m₁ ω), w ω ≤ divProb G S X v) →
        ∀ r : ℕ, Squarefree r →
          ∑ ω ∈ s.filter (fun ω => r ∣ m₀ ω * m₁ ω), w ω ≤ C * (r : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨C, hC, hcs⟩ := two_copy_cauchy_schwarz_one_third G S
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcs] with X hX Ω s w m₀ m₁ hw hm₀ hm₁ r hr
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr.ne_zero
  calc ∑ ω ∈ s.filter (fun ω => r ∣ m₀ ω * m₁ ω), w ω
      ≤ ∑ d ∈ r.divisors,
          Real.sqrt ((∑ ω ∈ s.filter (fun ω => d ∣ m₀ ω), w ω) *
            (∑ ω ∈ s.filter (fun ω => (r / d) ∣ m₁ ω), w ω)) :=
        weighted_pair_div_le_cauchy_schwarz s w hw m₀ m₁ hr_pos
    _ ≤ ∑ d ∈ r.divisors, Real.sqrt (divProb G S X d * divProb G S X (r / d)) := by
        refine Finset.sum_le_sum fun d _ => Real.sqrt_le_sqrt ?_
        exact mul_le_mul (hm₀ d) (hm₁ (r / d))
          (Finset.sum_nonneg fun ω hω => hw ω (Finset.mem_filter.mp hω).1)
          (divProb_nonneg G S X d)
    _ ≤ C * (r : ℝ) ^ (-(1 / 3 : ℝ)) := hX r hr

end PowerSavingDivisibility

/-! ## 2. Full dyadic bad-field exclusion (`abelian.tex` `#L280-L291`, `rankanalytic.tex` `#L122-L148`) -/

section DyadicBadFieldExclusion

/-- Abstract dyadic bad-field family (e.g. `ε`-bad extensions `U / K_h` of degree `≤ p^n D`):
- `disc U ≥ 1` is the absolute discriminant `Δ_U`,
- `rad U` is the squarefree support radical `r_U` outside `pN`,
- `disc_le` is the discriminant-support bound `Δ_U ≤ C_disc * r_U ^ D_*` (matching
  `Bridge.CurveDiscriminant`),
- `dyadic_count` is the LOS bad-field count `#{U : Δ_U ∈ [Y, 2Y)} ≤ C_bad * Y^(ε + δ)`. -/
structure DyadicBadFamily (𝒰 : Type*) where
  disc : 𝒰 → ℝ
  rad : 𝒰 → ℕ
  D_star : ℝ
  C_disc : ℝ
  C_bad : ℝ
  eps : ℝ
  delta : ℝ
  hD_pos : 0 < D_star
  hC_disc_pos : 0 < C_disc
  hC_bad_nn : 0 ≤ C_bad
  heps : eps < 1 / (12 * D_star)
  hdelta : delta ≤ 1 / (12 * D_star)
  hrad_sqfree : ∀ U : 𝒰, Squarefree (rad U)
  hdisc_ge1 : ∀ U : 𝒰, 1 ≤ disc U
  hdisc_le : ∀ U : 𝒰, disc U ≤ C_disc * ((rad U : ℝ) ^ D_star)
  dyadicSet : ℝ → Finset 𝒰
  mem_dyadicSet : ∀ (Y : ℝ) (U : 𝒰), 1 ≤ Y → (U ∈ dyadicSet Y ↔ Y ≤ disc U ∧ disc U < 2 * Y)
  dyadic_card_le : ∀ Y : ℝ, 1 ≤ Y → ((dyadicSet Y).card : ℝ) ≤ C_bad * Y ^ (eps + delta)

/-- Single dyadic block bound (`abelian.tex` `#L286-L288`):
if `prob (rad U) ≤ C_p * (rad U)^(-1/3)` for all `U`, then on any dyadic block `[Y, 2Y)` (`Y ≥ 1`),
`∑_{U ∈ [Y, 2Y)} prob (rad U) ≤ C_bad * C_p * C_disc^(1/(3 D_*)) * Y^(eps + delta - 1/(3 D_*))`. -/
theorem dyadic_block_bad_field_sum_le {𝒰 : Type*} (F : DyadicBadFamily 𝒰)
    (prob : ℕ → ℝ) {C_p : ℝ} (hCp : 0 ≤ C_p)
    (hprob : ∀ r : ℕ, Squarefree r → prob r ≤ C_p * (r : ℝ) ^ (-(1 / 3 : ℝ)))
    {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ U ∈ F.dyadicSet Y, prob (F.rad U) ≤
      (F.C_bad * C_p * F.C_disc ^ (1 / (3 * F.D_star))) *
        Y ^ (F.eps + F.delta - 1 / (3 * F.D_star)) := by
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hC_disc_pos : 0 < F.C_disc := F.hC_disc_pos
  have hC_bad_nn : 0 ≤ F.C_bad := F.hC_bad_nn
  have hD_pos : 0 < F.D_star := F.hD_pos
  have hterm : ∀ U ∈ F.dyadicSet Y,
      prob (F.rad U) ≤
        C_p * F.C_disc ^ (1 / (3 * F.D_star)) * Y ^ (-(1 / (3 * F.D_star))) := by
    intro U hU
    have hYU : Y ≤ F.disc U := ((F.mem_dyadicSet Y U hY).mp hU).1
    have hr_pos : (0 : ℝ) < (F.rad U : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (F.hrad_sqfree U).ne_zero)
    have hY_div_le : Y / F.C_disc ≤ (F.rad U : ℝ) ^ F.D_star := by
      rw [div_le_iff₀ F.hC_disc_pos]
      have h := hYU.trans (F.hdisc_le U)
      linarith
    have hr_lo : (Y / F.C_disc) ^ (1 / F.D_star) ≤ (F.rad U : ℝ) := by
      calc (Y / F.C_disc) ^ (1 / F.D_star)
          ≤ ((F.rad U : ℝ) ^ F.D_star) ^ (1 / F.D_star) :=
            Real.rpow_le_rpow (div_nonneg hY_pos.le F.hC_disc_pos.le) hY_div_le
              (one_div_nonneg.mpr F.hD_pos.le)
        _ = (F.rad U : ℝ) := by
            rw [← Real.rpow_mul hr_pos.le, mul_one_div_cancel F.hD_pos.ne', Real.rpow_one]
    have hr_neg_le : (F.rad U : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        F.C_disc ^ (1 / (3 * F.D_star)) * Y ^ (-(1 / (3 * F.D_star))) := by
      have h1 : (F.rad U : ℝ) ^ (-(1 / 3 : ℝ)) ≤
          ((Y / F.C_disc) ^ (1 / F.D_star)) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hr_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hr_lo (by norm_num))
      have h2 : ((Y / F.C_disc) ^ (1 / F.D_star)) ^ (-(1 / 3 : ℝ)) =
          F.C_disc ^ (1 / (3 * F.D_star)) * Y ^ (-(1 / (3 * F.D_star))) := by
        rw [← Real.rpow_mul (div_nonneg hY_pos.le F.hC_disc_pos.le),
            Real.div_rpow hY_pos.le F.hC_disc_pos.le]
        have hexp : (1 / F.D_star) * (-(1 / 3 : ℝ)) = -(1 / (3 * F.D_star)) := by ring
        rw [hexp, Real.rpow_neg F.hC_disc_pos.le, div_inv_eq_mul, mul_comm]
      exact h2 ▸ h1
    calc prob (F.rad U)
        ≤ C_p * (F.rad U : ℝ) ^ (-(1 / 3 : ℝ)) := hprob (F.rad U) (F.hrad_sqfree U)
      _ ≤ C_p * (F.C_disc ^ (1 / (3 * F.D_star)) * Y ^ (-(1 / (3 * F.D_star)))) :=
          mul_le_mul_of_nonneg_left hr_neg_le hCp
      _ = C_p * F.C_disc ^ (1 / (3 * F.D_star)) * Y ^ (-(1 / (3 * F.D_star))) := by ring
  calc ∑ U ∈ F.dyadicSet Y, prob (F.rad U)
      ≤ ∑ _U ∈ F.dyadicSet Y,
          C_p * F.C_disc ^ (1 / (3 * F.D_star)) * Y ^ (-(1 / (3 * F.D_star))) :=
        Finset.sum_le_sum hterm
    _ = ((F.dyadicSet Y).card : ℝ) *
          (C_p * F.C_disc ^ (1 / (3 * F.D_star)) * Y ^ (-(1 / (3 * F.D_star)))) := by simp
    _ ≤ (F.C_bad * Y ^ (F.eps + F.delta)) *
          (C_p * F.C_disc ^ (1 / (3 * F.D_star)) * Y ^ (-(1 / (3 * F.D_star)))) :=
        mul_le_mul_of_nonneg_right (F.dyadic_card_le Y hY) (by positivity)
    _ = (F.C_bad * C_p * F.C_disc ^ (1 / (3 * F.D_star))) *
          (Y ^ (F.eps + F.delta) * Y ^ (-(1 / (3 * F.D_star)))) := by ring
    _ = (F.C_bad * C_p * F.C_disc ^ (1 / (3 * F.D_star))) *
          Y ^ (F.eps + F.delta - 1 / (3 * F.D_star)) := by
        rw [← Real.rpow_add hY_pos, sub_eq_add_neg]

/-- Every bad field `U` with `Y₀ ≤ disc U` belongs to a unique dyadic block `2^j * Y₀`. -/
lemma exists_dyadic_block_of_ge {𝒰 : Type*} (F : DyadicBadFamily 𝒰) {Y₀ : ℝ} (hY₀ : 1 ≤ Y₀)
    {U : 𝒰} (hU : Y₀ ≤ F.disc U) :
    ∃ j : ℕ, U ∈ F.dyadicSet ((2 : ℝ) ^ j * Y₀) := by
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le zero_lt_one hY₀
  have hratio_ge1 : 1 ≤ F.disc U / Y₀ := (one_le_div hY₀_pos).mpr hU
  let j : ℕ := Nat.floor (Real.log (F.disc U / Y₀) / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnonneg : 0 ≤ Real.log (F.disc U / Y₀) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le
  have hj_le : (j : ℝ) ≤ Real.log (F.disc U / Y₀) / Real.log 2 := Nat.floor_le hnonneg
  have hj_lt : Real.log (F.disc U / Y₀) / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2j_le : (2 : ℝ) ^ j ≤ F.disc U / Y₀ := by
    have h1 : Real.log ((2 : ℝ) ^ j) ≤ Real.log (F.disc U / Y₀) := by
      rw [Real.log_pow]
      exact (le_div_iff₀ hlog2_pos).mp hj_le
    by_contra hlt
    push Not at hlt
    have := Real.log_lt_log (by positivity) hlt
    linarith
  have h2j_lt : F.disc U / Y₀ < 2 * (2 : ℝ) ^ j := by
    have h1 : Real.log (F.disc U / Y₀) < Real.log (2 * (2 : ℝ) ^ j) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h := (div_lt_iff₀ hlog2_pos).mp hj_lt
      linarith
    by_contra hle
    push Not at hle
    have := Real.log_le_log (by positivity) hle
    linarith
  have hYj_ge1 : 1 ≤ (2 : ℝ) ^ j * Y₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hY₀
  refine ⟨j, (F.mem_dyadicSet _ U hYj_ge1).mpr ⟨?_, ?_⟩⟩
  · exact (le_div_iff₀ hY₀_pos).mp h2j_le
  · have h := (div_lt_iff₀ hY₀_pos).mp h2j_lt
    linarith

private lemma sum_biUnion_subset_le {α Ω : Type*} [DecidableEq Ω] (s : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ ω ∈ s, 0 ≤ w ω) (t : Finset α) (f : α → Finset Ω) (hf : ∀ a ∈ t, f a ⊆ s) :
    ∑ ω ∈ t.biUnion f, w ω ≤ ∑ a ∈ t, ∑ ω ∈ f a, w ω := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a u hau ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hau]
    have hui := Finset.sum_union_inter (s₁ := f a) (s₂ := u.biUnion f) (f := w)
    have hinter : 0 ≤ ∑ ω ∈ f a ∩ u.biUnion f, w ω :=
      Finset.sum_nonneg fun ω hω =>
        hw ω (hf a (Finset.mem_insert_self a u) (Finset.mem_inter.mp hω).1)
    have ih' := ih fun d hd => hf d (Finset.mem_insert_of_mem hd)
    linarith

/-- **Full finite-history bad-field union bound (`abelian.tex` `#L281-L291`):**
For ANY finite weighted space `(Ω, w)` (`w ≥ 0`), ANY support map `P_supp : Ω → ℕ`, and ANY
threshold `Y₀ ≥ 1`, if every squarefree `r` satisfies `∑_{r ∣ P_supp ω} w ω ≤ C_p * r^(-1/3)`,
then the total weight of histories supporting ANY bad field `U ∈ 𝒰` with `disc U ≥ Y₀` is at most
`∑' j : ℕ, C_tot * (2^j * Y₀)^(-(1/(3 D_*) - eps - delta))`. -/
theorem bad_field_event_weight_le_dyadic_tsum {𝒰 Ω : Type*} (F : DyadicBadFamily 𝒰)
    (s : Finset Ω) (w : Ω → ℝ) (hw : ∀ ω ∈ s, 0 ≤ w ω) (P_supp : Ω → ℕ)
    {C_p : ℝ} (hCp : 0 ≤ C_p)
    (hprob : ∀ r : ℕ, Squarefree r →
      ∑ ω ∈ s.filter (fun ω => r ∣ P_supp ω), w ω ≤ C_p * (r : ℝ) ^ (-(1 / 3 : ℝ)))
    {Y₀ : ℝ} (hY₀ : 1 ≤ Y₀) :
    ∑ ω ∈ s.filter (fun ω => ∃ U : 𝒰, Y₀ ≤ F.disc U ∧ F.rad U ∣ P_supp ω), w ω ≤
      ∑' j : ℕ,
        (F.C_bad * C_p * F.C_disc ^ (1 / (3 * F.D_star))) *
          ((2 : ℝ) ^ j * Y₀) ^ (F.eps + F.delta - 1 / (3 * F.D_star)) := by
  -- Since `s` is finite, pick a finite `J` covering all `ω ∈ s` that witness some `U` with `disc U ≥ Y₀`.
  let badHist := s.filter (fun ω => ∃ U : 𝒰, Y₀ ≤ F.disc U ∧ F.rad U ∣ P_supp ω)
  have hchoose : ∀ ω ∈ badHist, ∃ j : ℕ, ∃ U ∈ F.dyadicSet ((2 : ℝ) ^ j * Y₀), F.rad U ∣ P_supp ω := by
    intro ω hω
    obtain ⟨U, hYU, hrad⟩ := (Finset.mem_filter.mp hω).2
    obtain ⟨j, hj⟩ := exists_dyadic_block_of_ge F hY₀ hYU
    exact ⟨j, U, hj, hrad⟩
  let jOf : Ω → ℕ := fun ω =>
    if h : ω ∈ badHist then Classical.choose (hchoose ω h) else 0
  let J : ℕ := badHist.sup jOf + 1
  have hsub_J : badHist ⊆
      (Finset.range J).biUnion (fun j =>
        (F.dyadicSet ((2 : ℝ) ^ j * Y₀)).biUnion (fun U =>
          s.filter (fun ω => F.rad U ∣ P_supp ω))) := by
    intro ω hω
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    have hlt : jOf ω < J := Nat.lt_succ_of_le (Finset.le_sup (f := jOf) hω)
    have hspec := Classical.choose_spec (hchoose ω hω)
    obtain ⟨U, hUmem, hUdvd⟩ := hspec
    refine ⟨jOf ω, hlt, U, ?_, (Finset.mem_filter.mp hω).1, hUdvd⟩
    simpa [jOf, hω] using hUmem
  have hfin_le :
      ∑ ω ∈ badHist, w ω ≤
        ∑ j ∈ Finset.range J,
          (F.C_bad * C_p * F.C_disc ^ (1 / (3 * F.D_star))) *
            ((2 : ℝ) ^ j * Y₀) ^ (F.eps + F.delta - 1 / (3 * F.D_star)) := by
    let gU : 𝒰 → Finset Ω := fun U => s.filter (fun ω => F.rad U ∣ P_supp ω)
    calc ∑ ω ∈ badHist, w ω
        ≤ ∑ ω ∈ (Finset.range J).biUnion (fun j =>
            (F.dyadicSet ((2 : ℝ) ^ j * Y₀)).biUnion gU), w ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_J fun ω hω _ => by
            obtain ⟨j, _, hωj⟩ := Finset.mem_biUnion.mp hω
            obtain ⟨U, _, hωU⟩ := Finset.mem_biUnion.mp hωj
            exact hw ω (Finset.mem_filter.mp hωU).1
      _ ≤ ∑ j ∈ Finset.range J, ∑ ω ∈ (F.dyadicSet ((2 : ℝ) ^ j * Y₀)).biUnion gU, w ω :=
          sum_biUnion_subset_le s w hw (Finset.range J)
            (fun j => (F.dyadicSet ((2 : ℝ) ^ j * Y₀)).biUnion gU) fun j _ ω hω => by
            obtain ⟨U, _, hωU⟩ := Finset.mem_biUnion.mp hω
            exact (Finset.mem_filter.mp hωU).1
      _ ≤ ∑ j ∈ Finset.range J, ∑ U ∈ F.dyadicSet ((2 : ℝ) ^ j * Y₀),
            ∑ ω ∈ gU U, w ω :=
          Finset.sum_le_sum fun j _ =>
            sum_biUnion_subset_le s w hw (F.dyadicSet ((2 : ℝ) ^ j * Y₀)) gU
              (fun _ _ => Finset.filter_subset _ _)
      _ ≤ ∑ j ∈ Finset.range J,
            (F.C_bad * C_p * F.C_disc ^ (1 / (3 * F.D_star))) *
              ((2 : ℝ) ^ j * Y₀) ^ (F.eps + F.delta - 1 / (3 * F.D_star)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hYj : 1 ≤ (2 : ℝ) ^ j * Y₀ :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hY₀
          exact dyadic_block_bad_field_sum_le F
            (fun r => ∑ ω ∈ s.filter (fun ω => r ∣ P_supp ω), w ω) hCp hprob hYj
  -- Show the geometric tail series is summable and nonneg, so finite partial sum ≤ `tsum`.
  have hC_disc_pos : 0 < F.C_disc := F.hC_disc_pos
  have hC_bad_nn : 0 ≤ F.C_bad := F.hC_bad_nn
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le zero_lt_one hY₀
  let α : ℝ := 1 / (3 * F.D_star) - F.eps - F.delta
  have hα : 0 < α := by
    dsimp only [α]
    have hD := F.hD_pos
    have hheq : 1 / (3 * F.D_star) = 4 / (12 * F.D_star) := by field_simp [hD.ne']; ring
    have hlt : 1 / (12 * F.D_star) + 1 / (12 * F.D_star) < 1 / (3 * F.D_star) := by
      rw [hheq]
      have hsum : 1 / (12 * F.D_star) + 1 / (12 * F.D_star) = 2 / (12 * F.D_star) := by ring
      rw [hsum]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith [F.heps, F.hdelta]
  have hsumm : Summable (fun j : ℕ =>
      (F.C_bad * C_p * F.C_disc ^ (1 / (3 * F.D_star))) *
        ((2 : ℝ) ^ j * Y₀) ^ (F.eps + F.delta - 1 / (3 * F.D_star))) := by
    let r : ℝ := (2 : ℝ) ^ (-α)
    have hr_nn : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num) (-α)).le
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_lt_one_iff₀]
      right; exact Real.one_lt_rpow (by norm_num) hα
    have hgeom : Summable (fun j : ℕ =>
        ((F.C_bad * C_p * F.C_disc ^ (1 / (3 * F.D_star))) * Y₀ ^ (-α)) * r ^ j) :=
      (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
    refine hgeom.congr fun j => ?_
    have hexp : F.eps + F.delta - 1 / (3 * F.D_star) = -α := by dsimp only [α]; ring
    rw [hexp, Real.mul_rpow (by positivity) (by linarith)]
    have h2 : ((2 : ℝ) ^ j) ^ (-α) = r ^ j := by
      dsimp only [r]
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [h2]; ring
  exact hfin_le.trans (hsumm.sum_le_tsum (Finset.range J) fun j _ => by positivity)

/-- **Two-copy dyadic bad-field exclusion (`abelian.tex` `#L280-L291`, `rankanalytic.tex` `#L134-L148`):**
For ANY finite nontrivial group `G`, fixed excluded `S : PrimeSet`, dyadic bad-field family `F`,
and cutoff `Y₀(X) → ∞` (e.g. `exp ((log X)^(η / 3))` or `exp ((log X)^(1 / 3))`),
there is a single `o(1)` upper bound `E(X) → 0` valid UNIFORMLY over ALL finite weighted pair spaces
`(Ω, w, m₀, m₁)` whose marginals are bounded by `divProb G S X`:
the total weight of histories supporting ANY `U ∈ 𝒰` with `disc U ≥ Y₀(X)` and `rad U ∣ m₀ * m₁`
is at most `E(X) → 0`. -/
theorem two_copy_bad_field_prob_tendsto_zero
    (G : Type*) [Group G] [Fintype G] [Nontrivial G] (S : PrimeSet)
    {𝒰 : Type*} (F : DyadicBadFamily 𝒰) (Y₀ : ℝ → ℝ) (hY₀ : Tendsto Y₀ atTop atTop) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (m₀ m₁ : Ω → ℕ),
        (∀ ω ∈ s, 0 ≤ w ω) →
        (∀ u : ℕ, ∑ ω ∈ s.filter (fun ω => u ∣ m₀ ω), w ω ≤ divProb G S X u) →
        (∀ v : ℕ, ∑ ω ∈ s.filter (fun ω => v ∣ m₁ ω), w ω ≤ divProb G S X v) →
        ∑ ω ∈ s.filter (fun ω => ∃ U : 𝒰, Y₀ X ≤ F.disc U ∧ F.rad U ∣ m₀ ω * m₁ ω), w ω ≤ E X := by
  obtain ⟨C_p, hCp, h2copy⟩ := two_copy_div_le_rpow_neg_one_third G S
  let C_tot : ℝ := F.C_bad * C_p * F.C_disc ^ (1 / (3 * F.D_star))
  let α : ℝ := 1 / (3 * F.D_star) - F.eps - F.delta
  have hα : 0 < α := by
    dsimp only [α]
    have hD := F.hD_pos
    have hheq : 1 / (3 * F.D_star) = 4 / (12 * F.D_star) := by field_simp [hD.ne']; ring
    have hlt : 1 / (12 * F.D_star) + 1 / (12 * F.D_star) < 1 / (3 * F.D_star) := by
      rw [hheq]
      have hsum : 1 / (12 * F.D_star) + 1 / (12 * F.D_star) = 2 / (12 * F.D_star) := by ring
      rw [hsum]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith [F.heps, F.hdelta]
  let E : ℝ → ℝ := fun X =>
    ∑' j : ℕ, C_tot * ((2 : ℝ) ^ j * Y₀ X) ^ (F.eps + F.delta - 1 / (3 * F.D_star))
  have hE_zero : Tendsto E atTop (𝓝 0) := by
    have hbase := dyadic_bad_field_sum_tendsto_zero hα Y₀ hY₀
    have hscaled : Tendsto (fun X => C_tot * ∑' j : ℕ, ((2 : ℝ) ^ j * Y₀ X) ^ (-α))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C_tot)).mul hbase
    refine hscaled.congr fun X => ?_
    dsimp only [E]
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hexp : -α = F.eps + F.delta - 1 / (3 * F.D_star) := by dsimp only [α]; ring
    rw [hexp]
  refine ⟨E, hE_zero, ?_⟩
  filter_upwards [h2copy, hY₀.eventually (eventually_ge_atTop (1 : ℝ))] with X hX hY₁
  intro Ω s w m₀ m₁ hw hm₀ hm₁
  exact bad_field_event_weight_le_dyadic_tsum F s w hw (fun ω => m₀ ω * m₁ ω) hCp.le
    (hX s w m₀ m₁ hw hm₀ hm₁) hY₁

/-- **Single-copy dyadic bad-field exclusion (`elementary.tex` `#L143-L148`):**
Under the scalar weighted law `eventProb G S X`, the probability that `m` supports ANY bad field
`U ∈ 𝒰` with `disc U ≥ Y₀(X)` tends to `0`. -/
theorem single_copy_bad_field_prob_tendsto_zero
    (G : Type*) [Group G] [Fintype G] [Nontrivial G] (S : PrimeSet)
    {𝒰 : Type*} (F : DyadicBadFamily 𝒰) (Y₀ : ℝ → ℝ) (hY₀ : Tendsto Y₀ atTop atTop) :
    Tendsto (fun X : ℝ =>
      eventProb G S X (fun m => ∃ U : 𝒰, Y₀ X ≤ F.disc U ∧ F.rad U ∣ m))
      atTop (𝓝 0) := by
  obtain ⟨C_p, hCp, h1copy⟩ := divProb_le_rpow_neg_one_third G S
  let C_tot : ℝ := F.C_bad * C_p * F.C_disc ^ (1 / (3 * F.D_star))
  let α : ℝ := 1 / (3 * F.D_star) - F.eps - F.delta
  have hα : 0 < α := by
    dsimp only [α]
    have hD := F.hD_pos
    have hheq : 1 / (3 * F.D_star) = 4 / (12 * F.D_star) := by field_simp [hD.ne']; ring
    have hlt : 1 / (12 * F.D_star) + 1 / (12 * F.D_star) < 1 / (3 * F.D_star) := by
      rw [hheq]
      have hsum : 1 / (12 * F.D_star) + 1 / (12 * F.D_star) = 2 / (12 * F.D_star) := by ring
      rw [hsum]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith [F.heps, F.hdelta]
  let E : ℝ → ℝ := fun X =>
    ∑' j : ℕ, C_tot * ((2 : ℝ) ^ j * Y₀ X) ^ (F.eps + F.delta - 1 / (3 * F.D_star))
  have hE_zero : Tendsto E atTop (𝓝 0) := by
    have hbase := dyadic_bad_field_sum_tendsto_zero hα Y₀ hY₀
    have hscaled : Tendsto (fun X => C_tot * ∑' j : ℕ, ((2 : ℝ) ^ j * Y₀ X) ^ (-α))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C_tot)).mul hbase
    refine hscaled.congr fun X => ?_
    dsimp only [E]
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hexp : -α = F.eps + F.delta - 1 / (3 * F.D_star) := by dsimp only [α]; ring
    rw [hexp]
  refine squeeze_zero' (Eventually.of_forall fun X => eventProb_nonneg G S X _) ?_ hE_zero
  filter_upwards [h1copy, hY₀.eventually (eventually_ge_atTop (1 : ℝ))] with X hX hY₁
  let w : ℕ → ℝ := fun m => conductorWeight G S m / D_sum G S X
  have hw : ∀ m ∈ Finset.Icc 1 ⌊X⌋₊, 0 ≤ w m := fun m _ =>
    div_nonneg (conductorWeight_nonneg G S m) (D_sum_nonneg G S X)
  have hprob : ∀ r : ℕ, Squarefree r →
      ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m => r ∣ m), w m ≤ C_p * (r : ℝ) ^ (-(1 / 3 : ℝ)) := by
    intro r hr
    have heq : ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m => r ∣ m), w m = divProb G S X r := by
      dsimp only [w]
      rw [← Finset.sum_div]
      unfold divProb D_div_sum
      congr 1
    rw [heq]
    exact hX r hr
  have hbound := bad_field_event_weight_le_dyadic_tsum F (Finset.Icc 1 ⌊X⌋₊) w hw id hCp.le hprob hY₁
  unfold eventProb
  rw [Finset.sum_div]
  exact hbound

end DyadicBadFieldExclusion

/-! ## 3. Concrete geometric interval partition & collision/omission bounds -/

section GeometricIntervals

/-- Right/left endpoints of geometric intervals `H_j = H_min * (1 + ρ)^j`. -/
def geomEnd (H_min ρ : ℝ) (j : ℕ) : ℝ :=
  H_min * (1 + ρ) ^ j

/-- Number of complete geometric intervals of ratio `1 + ρ` inside `[H_min, H_max]`. -/
def geomCount (H_min H_max ρ : ℝ) : ℕ :=
  ⌊Real.log (H_max / H_min) / Real.log (1 + ρ)⌋₊

lemma geomEnd_pos {H_min ρ : ℝ} (hH : 0 < H_min) (hρ : 0 < ρ) (j : ℕ) :
    0 < geomEnd H_min ρ j := by
  unfold geomEnd; positivity

lemma geomEnd_strictMono {H_min ρ : ℝ} (hH : 0 < H_min) (hρ : 0 < ρ) :
    StrictMono (geomEnd H_min ρ) := by
  intro i j hij
  unfold geomEnd
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by linarith) hij) hH

lemma geomEnd_succ (H_min ρ : ℝ) (j : ℕ) :
    geomEnd H_min ρ (j + 1) = (1 + ρ) * geomEnd H_min ρ j := by
  unfold geomEnd
  rw [pow_succ]; ring

lemma geomEnd_ge_min {H_min ρ : ℝ} (hH : 0 < H_min) (hρ : 0 ≤ ρ) (j : ℕ) :
    H_min ≤ geomEnd H_min ρ j := by
  unfold geomEnd
  calc H_min = H_min * 1 := (mul_one H_min).symm
    _ ≤ H_min * (1 + ρ) ^ j := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hH.le

lemma geomEnd_succ_le_max {H_min H_max ρ : ℝ} (hH : 0 < H_min) (hHm : H_min ≤ H_max)
    (hρ : 0 < ρ) {j : ℕ} (hj : j < geomCount H_min H_max ρ) :
    geomEnd H_min ρ (j + 1) ≤ H_max := by
  have hj1 : j + 1 ≤ geomCount H_min H_max ρ := hj
  have hlog_pos : 0 < Real.log (1 + ρ) := Real.log_pos (by linarith)
  have hratio_ge1 : 1 ≤ H_max / H_min := (one_le_div hH).mpr hHm
  have hnonneg : 0 ≤ Real.log (H_max / H_min) / Real.log (1 + ρ) :=
    div_nonneg (Real.log_nonneg hratio_ge1) hlog_pos.le
  have hle_fl : ((j + 1 : ℕ) : ℝ) ≤ Real.log (H_max / H_min) / Real.log (1 + ρ) :=
    (Nat.cast_le.mpr hj1).trans (Nat.floor_le hnonneg)
  have hlog_le : Real.log ((1 + ρ) ^ (j + 1)) ≤ Real.log (H_max / H_min) := by
    rw [Real.log_pow]
    exact (le_div_iff₀ hlog_pos).mp hle_fl
  have hpow_le : (1 + ρ) ^ (j + 1) ≤ H_max / H_min := by
    by_contra hlt
    push Not at hlt
    have := Real.log_lt_log (div_pos (lt_of_lt_of_le hH hHm) hH) hlt
    linarith
  unfold geomEnd
  have h := (le_div_iff₀ hH).mp hpow_le
  linarith

/-- Concrete geometric intervals `(H_j, H_{j+1}]` are pairwise disjoint. -/
theorem geomInterval_pairwise_disjoint {H_min ρ : ℝ} (hH : 0 < H_min) (hρ : 0 < ρ)
    {i j : ℕ} (hne : i ≠ j) (x : ℝ) :
    ¬ (geomEnd H_min ρ i < x ∧ x ≤ geomEnd H_min ρ (i + 1) ∧
       geomEnd H_min ρ j < x ∧ x ≤ geomEnd H_min ρ (j + 1)) := by
  rintro ⟨hi1, hi2, hj1, hj2⟩
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · have hle : geomEnd H_min ρ (i + 1) ≤ geomEnd H_min ρ j :=
      (geomEnd_strictMono hH hρ).monotone hij
    linarith
  · have hle : geomEnd H_min ρ (j + 1) ≤ geomEnd H_min ρ i :=
      (geomEnd_strictMono hH hρ).monotone hji
    linarith

/-- Omitted final incomplete interval `(H_K, H_max]` has `H_max ≤ (1 + ρ) * H_K`, so its
prime-reciprocal mass is at most `ρ + 1 / H_min` (`elementary.tex` `#L100-L101`, `abelian.tex` `#L176`). -/
theorem geomInterval_omitted_tail_le {H_min H_max ρ : ℝ} (hH : 0 < H_min)
    (hρ : 0 < ρ) :
    let K := geomCount H_min H_max ρ
    let a := geomEnd H_min ρ K
    H_max ≤ (1 + ρ) * a ∧
      ∑ p ∈ (Finset.Icc 1 ⌊H_max⌋₊).filter
          (fun (p : ℕ) => p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ H_max),
        (1 : ℝ) / (p : ℝ) ≤ ρ + 1 / H_min := by
  intro K a
  have hlog_pos : 0 < Real.log (1 + ρ) := Real.log_pos (by linarith)
  have hlt_fl : Real.log (H_max / H_min) / Real.log (1 + ρ) < (K : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlog_lt : Real.log (H_max / H_min) < Real.log ((1 + ρ) ^ (K + 1)) := by
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hlog_pos).mp hlt_fl
  have hpow_le : H_max / H_min ≤ (1 + ρ) ^ (K + 1) := by
    by_contra hlt
    push Not at hlt
    have := Real.log_lt_log (by positivity) hlt
    linarith
  have hmax_le : H_max ≤ (1 + ρ) * a := by
    have h1 := (div_le_iff₀ hH).mp hpow_le
    have h2 : (1 + ρ) * a = (1 + ρ) ^ (K + 1) * H_min := by
      dsimp only [a, geomEnd]; rw [pow_succ]; ring
    linarith
  refine ⟨hmax_le, ?_⟩
  have ha_ge : H_min ≤ a := geomEnd_ge_min hH hρ.le K
  have ha_pos : 0 < a := lt_of_lt_of_le hH ha_ge
  have h1 := sum_prime_inv_short_interval_le ha_pos hρ.le hmax_le
  have h2 : 1 / a ≤ 1 / H_min := one_div_le_one_div_of_le hH ha_ge
  linarith

/-- **Concrete geometric collision cut (`abelian.tex` `#L172-L218`):**
On `[exp ((log X)^η), X^(1/4)]` with endpoint ratio `1 + (log X)⁻²` (for any `η > 0`, e.g. `1/20`),
the probability of two distinct conductor primes falling in the same interval tends to `0`. -/
theorem geomInterval_collision_tendsto_zero
    (G : Type*) [Group G] [Fintype G] [Nontrivial G] (S : PrimeSet)
    {η : ℝ} (hη : 0 < η) (hη_lt : η < 1) :
    Tendsto (fun X : ℝ =>
      let H_min := Real.exp ((Real.log X) ^ η)
      let H_max := X ^ (1 / 4 : ℝ)
      let ρ := (Real.log X)⁻¹ ^ 2
      eventProb G S X (hasIntervalCollision
        (Finset.range (geomCount H_min H_max ρ))
        (geomEnd H_min ρ) (fun j => geomEnd H_min ρ (j + 1))))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hcol⟩ := eventProb_interval_collision_le G S
  have hrate := geometric_collision_rate_tendsto_zero hη
  have hC_rate : Tendsto (fun X : ℝ =>
      C * (((Real.log X)⁻¹ ^ 2 + 1 / Real.exp ((Real.log X) ^ η)) * Real.log (Real.log X)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hrate
  -- Eventually `exp ((log X)^η) ≤ X^(1/4)` since `(log X)^η / log X = (log X)^(η - 1) → 0`.
  have hpow_zero : Tendsto (fun X : ℝ => (Real.log X) ^ (η - 1)) atTop (𝓝 0) := by
    have hneg : 0 < 1 - η := by linarith
    have h := (tendsto_rpow_neg_atTop hneg).comp Real.tendsto_log_atTop
    refine h.congr fun X => ?_
    dsimp only [Function.comp_apply]
    congr 1; ring
  refine squeeze_zero' (Eventually.of_forall fun X => eventProb_nonneg G S X _) ?_ hC_rate
  filter_upwards [hcol, eventually_gt_atTop (Real.exp 1),
    hpow_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with X hX_col hX_e hpow_lt
  let H_min := Real.exp ((Real.log X) ^ η)
  let H_max := X ^ (1 / 4 : ℝ)
  let ρ := (Real.log X)⁻¹ ^ 2
  dsimp only
  have hX_pos : 0 < X := lt_trans (Real.exp_pos 1) hX_e
  have hX_gt1 : 1 < X := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hX_e
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hH_min_pos : 0 < H_min := Real.exp_pos _
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hH_le : H_min ≤ H_max := by
    dsimp only [H_min, H_max]
    rw [Real.rpow_def_of_pos hX_pos]
    apply Real.exp_le_exp.mpr
    have h1 : (Real.log X) ^ η = (Real.log X) ^ (η - 1) * Real.log X := by
      rw [← Real.rpow_add_one hlogX_pos.ne', sub_add_cancel]
    rw [h1]
    nlinarith
  have hH_max_le_X : H_max ≤ X := by
    dsimp only [H_max]
    calc X ^ (1 / 4 : ℝ) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by norm_num)
      _ = X := Real.rpow_one X
  have hbd := hX_col (Finset.range (geomCount H_min H_max ρ))
    (geomEnd H_min ρ) (fun j => geomEnd H_min ρ (j + 1)) H_min ρ hH_min_pos hρ_pos.le
    (fun j hj => ⟨geomEnd_ge_min hH_min_pos hρ_pos.le j,
      (geomEnd_succ H_min ρ j).le,
      (geomEnd_succ_le_max hH_min_pos hH_le hρ_pos (Finset.mem_range.mp hj)).trans hH_max_le_X⟩)
    (fun i _ j _ hne p => geomInterval_pairwise_disjoint hH_min_pos hρ_pos hne (p : ℝ))
  simpa only [mul_assoc] using hbd

/-- **Large-range geometric collision cut (`rankanalytic.tex` `#L11-L41`):**
On `[X^δ, X^(1/3)]` with endpoint ratio `1 + (log X)⁻¹` (`0 < δ < 1/3`),
the collision probability tends to `0`. -/
theorem geomInterval_large_range_collision_tendsto_zero
    (G : Type*) [Group G] [Fintype G] [Nontrivial G] (S : PrimeSet)
    {δ : ℝ} (hδ : 0 < δ) (hδ_lt : δ < 1 / 3) :
    Tendsto (fun X : ℝ =>
      let H_min := X ^ δ
      let H_max := X ^ (1 / 3 : ℝ)
      let ρ := (Real.log X)⁻¹
      eventProb G S X (hasIntervalCollision
        (Finset.range (geomCount H_min H_max ρ))
        (geomEnd H_min ρ) (fun j => geomEnd H_min ρ (j + 1))))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hcol⟩ := eventProb_interval_collision_le G S
  have hrate : Tendsto (fun X : ℝ =>
      C * (((Real.log X)⁻¹ + 1 / X ^ δ) * Real.log (Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u⁻¹ * Real.log u) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := (2 : ℝ)) |>.div_atTop Real.tendsto_sqrt_atTop)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        exact mul_nonneg (by positivity) (Real.log_nonneg hu)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu_pos : 0 < u := by linarith
        have hsq : Real.log u ≤ 2 * Real.sqrt u := by
          have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
          rw [Real.log_sqrt hu_pos.le] at h; linarith
        have hsq_eq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
        have hs_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        calc u⁻¹ * Real.log u ≤ u⁻¹ * (2 * Real.sqrt u) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 2 / Real.sqrt u := by field_simp [hu_pos.ne', hs_ne]; linarith
    have h2 : Tendsto (fun X : ℝ => (1 / X ^ δ) * Real.log (Real.log X)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (h1.comp Real.tendsto_log_atTop)
      · filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
        have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
        have hlog1 : 1 ≤ Real.log X := by
          have h := Real.log_le_log (Real.exp_pos 1) hX; rwa [Real.log_exp] at h
        exact mul_nonneg (by positivity) (Real.log_nonneg hlog1)
      · filter_upwards [eventually_ge_atTop (Real.exp (max 1 (2 / δ ^ 2)))] with X hX
        have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
        have hlogX_max : max 1 (2 / δ ^ 2) ≤ Real.log X := by
          have h := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at h
        have hlog1 : 1 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
        have hlogX_pos : 0 < Real.log X := by linarith
        have hlogX_ge : 2 / δ ^ 2 ≤ Real.log X := (le_max_right _ _).trans hlogX_max
        have hXδ_ge : Real.log X ≤ X ^ δ := by
          rw [Real.rpow_def_of_pos hX_pos]
          have h := Real.sum_le_exp_of_nonneg (mul_nonneg hlogX_pos.le hδ.le) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h
          have hmul : 2 ≤ δ ^ 2 * Real.log X := by
            have := (div_le_iff₀ (pow_pos hδ 2)).mp hlogX_ge; linarith
          have hsq : Real.log X ≤ (Real.log X * δ) ^ 2 / 2 := by
            calc Real.log X = Real.log X * 1 := (mul_one _).symm
              _ ≤ Real.log X * (δ ^ 2 * Real.log X / 2) :=
                  mul_le_mul_of_nonneg_left (by linarith) hlogX_pos.le
              _ = (Real.log X * δ) ^ 2 / 2 := by ring
          linarith [mul_nonneg hlogX_pos.le hδ.le]
        have hinv : 1 / X ^ δ ≤ (Real.log X)⁻¹ := by
          rw [one_div]; exact inv_anti₀ hlogX_pos hXδ_ge
        exact mul_le_mul_of_nonneg_right hinv (Real.log_nonneg hlog1)
    have hsum : Tendsto (fun X : ℝ => ((Real.log X)⁻¹ + 1 / X ^ δ) * Real.log (Real.log X))
        atTop (𝓝 (0 + 0)) := by
      refine ((h1.comp Real.tendsto_log_atTop).add h2).congr fun X => ?_
      dsimp only [Function.comp_apply]; ring
    rw [add_zero] at hsum
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hsum
  refine squeeze_zero' (Eventually.of_forall fun X => eventProb_nonneg G S X _) ?_ hrate
  filter_upwards [hcol, eventually_gt_atTop (Real.exp 1)] with X hX_col hX_e
  let H_min := X ^ δ
  let H_max := X ^ (1 / 3 : ℝ)
  let ρ := (Real.log X)⁻¹
  dsimp only
  have hX_pos : 0 < X := lt_trans (Real.exp_pos 1) hX_e
  have hX_gt1 : 1 < X := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hX_e
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hH_min_pos : 0 < H_min := Real.rpow_pos_of_pos hX_pos δ
  have hρ_pos : 0 < ρ := inv_pos.mpr hlogX_pos
  have hH_le : H_min ≤ H_max := Real.rpow_le_rpow_of_exponent_le hX_gt1.le hδ_lt.le
  have hH_max_le_X : H_max ≤ X := by
    calc X ^ (1 / 3 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by norm_num)
      _ = X := Real.rpow_one X
  have hbd := hX_col (Finset.range (geomCount H_min H_max ρ))
    (geomEnd H_min ρ) (fun j => geomEnd H_min ρ (j + 1)) H_min ρ hH_min_pos hρ_pos.le
    (fun j hj => ⟨geomEnd_ge_min hH_min_pos hρ_pos.le j,
      (geomEnd_succ H_min ρ j).le,
      (geomEnd_succ_le_max hH_min_pos hH_le hρ_pos (Finset.mem_range.mp hj)).trans hH_max_le_X⟩)
    (fun i _ j _ hne p => geomInterval_pairwise_disjoint hH_min_pos hρ_pos hne (p : ℝ))
  simpa only [mul_assoc] using hbd

end GeometricIntervals

/-! ## 4. LOS endpoint comparisons, Fourier denominator, and prime-count error bounds -/

section LOSEndpointAndIntervalErrors

/-- **`abelian.tex` `#L305-L306` (small bad-field discriminant comparison):**
For `η > 0`, uniformly over all `Δ ∈ [1, exp ((log X)^(η / 3))]` and all `H ≥ exp ((log X)^η)`,
`(log (3 * Δ)) ^ 2 / log H` is uniformly bounded by a quantity tending to `0`. -/
theorem los_small_bad_disc_ratio_tendsto_zero {η : ℝ} (hη : 0 < η) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ X : ℝ in atTop,
      ∀ Δ H : ℝ, 1 ≤ Δ → Δ ≤ Real.exp ((Real.log X) ^ (η / 3)) →
        Real.exp ((Real.log X) ^ η) ≤ H →
        (Real.log (3 * Δ)) ^ 2 / Real.log H ≤ E X := by
  let E : ℝ → ℝ := fun X => 4 * (Real.log X) ^ (-(η / 3))
  have hE_zero : Tendsto E atTop (𝓝 0) := by
    have h : Tendsto (fun X : ℝ => (Real.log X) ^ (-(η / 3))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < η / 3)).comp Real.tendsto_log_atTop
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul h
  refine ⟨E, hE_zero, ?_⟩
  have hpow_top : Tendsto (fun X : ℝ => (Real.log X) ^ (η / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < η / 3)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (Real.exp 1),
    hpow_top.eventually (eventually_ge_atTop (Real.log 3))] with X hX_e hlog3_le
  intro Δ H hΔ1 hΔ_hi hH_lo
  have hX_gt1 : 1 < X := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hX_e
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hlogH_ge : (Real.log X) ^ η ≤ Real.log H := by
    have h := Real.log_le_log (Real.exp_pos _) hH_lo
    rwa [Real.log_exp] at h
  have hlogH_pos : 0 < Real.log H := lt_of_lt_of_le (Real.rpow_pos_of_pos hlogX_pos η) hlogH_ge
  have hlog3Δ_nn : 0 ≤ Real.log (3 * Δ) := Real.log_nonneg (by linarith)
  have hlog3Δ_le : Real.log (3 * Δ) ≤ 2 * (Real.log X) ^ (η / 3) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h1 : Real.log Δ ≤ (Real.log X) ^ (η / 3) := by
      have h := Real.log_le_log (by linarith) hΔ_hi
      rwa [Real.log_exp] at h
    linarith
  have hsq_le : (Real.log (3 * Δ)) ^ 2 ≤ 4 * (Real.log X) ^ (2 * (η / 3)) := by
    calc (Real.log (3 * Δ)) ^ 2 ≤ (2 * (Real.log X) ^ (η / 3)) ^ 2 :=
          pow_le_pow_left₀ hlog3Δ_nn hlog3Δ_le 2
      _ = 4 * ((Real.log X) ^ (η / 3)) ^ 2 := by ring
      _ = 4 * (Real.log X) ^ (2 * (η / 3)) := by
          rw [← Real.rpow_natCast ((Real.log X) ^ (η / 3)) 2,
              ← Real.rpow_mul hlogX_pos.le]
          congr 2; push_cast; ring
  calc (Real.log (3 * Δ)) ^ 2 / Real.log H
      ≤ (4 * (Real.log X) ^ (2 * (η / 3))) / (Real.log X) ^ η :=
        div_le_div₀ (by positivity) hsq_le (Real.rpow_pos_of_pos hlogX_pos η) hlogH_ge
    _ = 4 * ((Real.log X) ^ (2 * (η / 3)) / (Real.log X) ^ η) := by ring
    _ = 4 * (Real.log X) ^ (-(η / 3)) := by
        rw [← Real.rpow_sub hlogX_pos]
        congr 2; ring

/-- Helper: for any `c > 0`, `α > 0`, and `m : ℕ`, `(log X)^m / exp (c * (log X)^α) → 0`. -/
theorem log_pow_div_exp_log_rpow_tendsto_zero {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (m : ℕ) :
    Tendsto (fun X : ℝ => (Real.log X) ^ m / Real.exp (c * (Real.log X) ^ α)) atTop (𝓝 0) := by
  let k : ℕ := ⌈(m : ℝ) / α⌉₊ + 1
  have hk_gt : (m : ℝ) < (k : ℝ) * α := by
    have h1 : (m : ℝ) / α ≤ (⌈(m : ℝ) / α⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(m : ℝ) / α⌉₊ : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    have h3 : (m : ℝ) / α < (k : ℝ) := lt_of_le_of_lt h1 h2
    exact (div_lt_iff₀ hα).mp h3
  have hsub_pos : 0 < (k : ℝ) * α - (m : ℝ) := sub_pos.mpr hk_gt
  let C_k : ℝ := (Nat.factorial k : ℝ) / c ^ k
  have hlim : Tendsto (fun u : ℝ => C_k * u ^ (-((k : ℝ) * α - (m : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C_k)).mul (tendsto_rpow_neg_atTop hsub_pos)
  have hsub : Tendsto (fun u : ℝ => u ^ m / Real.exp (c * u ^ α)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact div_nonneg (pow_nonneg (by linarith) m) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have hexp_ge : (c * u ^ α) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * u ^ α) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * u ^ α) (k + 1)
        have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
        have hsingle := Finset.single_le_sum (f := fun i => (c * u ^ α) ^ i / (Nat.factorial i : ℝ))
          (fun i _ => by positivity) hmem
        exact hsingle.trans h
      have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hden_pos : 0 < (c * u ^ α) ^ k / (Nat.factorial k : ℝ) := by positivity
      calc u ^ m / Real.exp (c * u ^ α)
          ≤ u ^ m / ((c * u ^ α) ^ k / (Nat.factorial k : ℝ)) :=
            div_le_div_of_nonneg_left (pow_nonneg hu_pos.le m) hden_pos hexp_ge
        _ = C_k * (u ^ m / (u ^ α) ^ k) := by
            dsimp only [C_k]; rw [mul_pow]; field_simp [hfac_pos.ne', (pow_pos hc k).ne',
              (pow_pos (Real.rpow_pos_of_pos hu_pos α) k).ne']
        _ = C_k * u ^ (-((k : ℝ) * α - (m : ℝ))) := by
            congr 1
            rw [← Real.rpow_natCast u m, ← Real.rpow_natCast (u ^ α) k,
                ← Real.rpow_mul hu_pos.le, ← Real.rpow_sub hu_pos]
            congr 1; ring
  exact hsub.comp Real.tendsto_log_atTop

/-- **`abelian.tex` `#L307-L308`, `rankanalytic.tex` `#L162-L163` (endpoint exceeds every fixed power of `log Δ_M`):**
For any `C_0 > 0`, `D_star > 0`, `A : ℕ`, `η > 0`,
`(log (C_0 * X ^ (2 * D_star))) ^ A / exp ((log X)^η) → 0`. -/
theorem los_endpoint_dominates_log_disc_pow {C_0 D_star η : ℝ} (hC : 0 < C_0) (hD : 0 < D_star)
    (hη : 0 < η) (A : ℕ) :
    Tendsto (fun X : ℝ =>
      (Real.log (C_0 * X ^ (2 * D_star))) ^ A / Real.exp ((Real.log X) ^ η))
      atTop (𝓝 0) := by
  let K : ℝ := (2 * D_star + 1) ^ A
  have hlim : Tendsto (fun X : ℝ => K * ((Real.log X) ^ A / Real.exp ((Real.log X) ^ η)))
      atTop (𝓝 0) := by
    have h := log_pow_div_exp_log_rpow_tendsto_zero (c := 1) (α := η) zero_lt_one hη A
    simpa only [one_mul, mul_zero] using (tendsto_const_nhds (x := K)).mul h
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (max 1 (1 / C_0) ^ (1 / (2 * D_star)) + 1)] with X hX
    have hX_gt1 : 1 < X := by
      have : 0 < (max 1 (1 / C_0)) ^ (1 / (2 * D_star)) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
      linarith
    have hX_pos : 0 < X := by linarith
    have h1 : 1 ≤ C_0 * X ^ (2 * D_star) := by
      have hbase : (max 1 (1 / C_0)) ^ (1 / (2 * D_star)) ≤ X := by linarith
      have hpow : max 1 (1 / C_0) ≤ X ^ (2 * D_star) := by
        calc max 1 (1 / C_0) = ((max 1 (1 / C_0)) ^ (1 / (2 * D_star))) ^ (2 * D_star) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
          _ ≤ X ^ (2 * D_star) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
      have h2 : 1 / C_0 ≤ X ^ (2 * D_star) := (le_max_right _ _).trans hpow
      have h3 := (div_le_iff₀ hC).mp h2
      linarith
    exact div_nonneg (pow_nonneg (Real.log_nonneg h1) A) (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop
        (Real.exp (max 1 (max (Real.log C_0) (|Real.log C_0| / (2 * D_star)))))] with X hX
    have hX_pos : 0 < X := lt_trans (Real.exp_pos _) hX
    have hlogX_gt : max 1 (max (Real.log C_0) (|Real.log C_0| / (2 * D_star))) < Real.log X := by
      have h := Real.log_lt_log (Real.exp_pos _) hX
      rwa [Real.log_exp] at h
    have hlogX_pos : 0 < Real.log X :=
      lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hlogX_gt)
    have hlogC_le : Real.log C_0 ≤ Real.log X :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogX_gt.le
    have hlog_eq : Real.log (C_0 * X ^ (2 * D_star)) = Real.log C_0 + 2 * D_star * Real.log X := by
      rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hX_pos _).ne', Real.log_rpow hX_pos]
    have hlog_le : Real.log (C_0 * X ^ (2 * D_star)) ≤ (2 * D_star + 1) * Real.log X := by
      rw [hlog_eq]; linarith
    have hlog_nn : 0 ≤ Real.log (C_0 * X ^ (2 * D_star)) := by
      rw [hlog_eq]
      have habs : |Real.log C_0| / (2 * D_star) ≤ Real.log X :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hlogX_gt.le
      have hmul : |Real.log C_0| ≤ 2 * D_star * Real.log X := by
        have := (div_le_iff₀ (by positivity : 0 < 2 * D_star)).mp habs; linarith
      linarith [neg_abs_le (Real.log C_0)]
    have hpow_le : (Real.log (C_0 * X ^ (2 * D_star))) ^ A ≤ K * (Real.log X) ^ A := by
      dsimp only [K]
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlog_nn hlog_le A
    calc (Real.log (C_0 * X ^ (2 * D_star))) ^ A / Real.exp ((Real.log X) ^ η)
        ≤ (K * (Real.log X) ^ A) / Real.exp ((Real.log X) ^ η) :=
          div_le_div_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = K * ((Real.log X) ^ A / Real.exp ((Real.log X) ^ η)) := by ring

/-- **`abelian.tex` `#L316-L325` (Fourier denominator absorption giving `o(1 / T^m)`):**
For ANY fixed `D > 0`, `p ≥ 1`, `k : ℕ`, `C_0 : ℝ`, `c_2 > 0`, `η > 0`, and `m : ℕ`:
`D * p ^ (k * (T^2 + C_0)) * exp (-c_2 * (log X)^(η / 2)) * T^m → 0`,
where `T = log (log X)`. -/
theorem fourier_denom_absorbs_exp_error {D p_val C_0 c_2 η : ℝ}
    (hD : 0 < D) (hp : 1 ≤ p_val) (hc2 : 0 < c_2) (hη : 0 < η) (k m : ℕ) :
    Tendsto (fun X : ℝ =>
      let T := Real.log (Real.log X)
      D * p_val ^ ((k : ℝ) * (T ^ 2 + C_0)) *
        Real.exp (-c_2 * (Real.log X) ^ (η / 2)) * T ^ m)
      atTop (𝓝 0) := by
  -- Use `(log u)^2 / u^(η/2) → 0`, so eventually `k * log p * (T^2 + C_0) ≤ (c_2 / 2) * (log X)^(η/2)`,
  -- leaving `D * exp (-(c_2 / 2) * (log X)^(η/2)) * (log X)^m → 0`!
  have hT2_div : Tendsto (fun u : ℝ => (Real.log u) ^ 2 / u ^ (η / 2)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun u : ℝ => (4 / (η / 4) ^ 2) * u ^ (-(η / 4))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 4 / (η / 4) ^ 2)).mul
        (tendsto_rpow_neg_atTop (by linarith : 0 < η / 4))
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact div_nonneg (sq_nonneg _) (by positivity)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have hα : 0 < η / 8 := by linarith
      have hlog_le : Real.log u ≤ (1 / (η / 8)) * u ^ (η / 8) := by
        have h1 : Real.log (u ^ (η / 8)) ≤ u ^ (η / 8) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (η / 8))
          linarith
        rw [Real.log_rpow hu_pos] at h1
        have h2 := (le_div_iff₀' hα).mpr h1
        linarith [show (1 / (η / 8)) * u ^ (η / 8) = u ^ (η / 8) / (η / 8) by ring]
      have hsq : (Real.log u) ^ 2 ≤ (1 / (η / 8)) ^ 2 * u ^ (η / 4) := by
        calc (Real.log u) ^ 2 ≤ ((1 / (η / 8)) * u ^ (η / 8)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg hu) hlog_le 2
          _ = (1 / (η / 8)) ^ 2 * (u ^ (η / 8)) ^ 2 := by ring
          _ = (1 / (η / 8)) ^ 2 * u ^ (η / 4) := by
              rw [← Real.rpow_natCast (u ^ (η / 8)) 2, ← Real.rpow_mul hu_pos.le]
              congr 2; push_cast; ring
      have hconst : (1 / (η / 8)) ^ 2 = 4 / (η / 4) ^ 2 := by field_simp [hη.ne']; ring
      rw [hconst] at hsq
      calc (Real.log u) ^ 2 / u ^ (η / 2)
          ≤ (4 / (η / 4) ^ 2 * u ^ (η / 4)) / u ^ (η / 2) :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ = (4 / (η / 4) ^ 2) * (u ^ (η / 4) / u ^ (η / 2)) := by ring
        _ = (4 / (η / 4) ^ 2) * u ^ (-(η / 4)) := by
            rw [← Real.rpow_sub hu_pos]; congr 2; ring
  have hmain : Tendsto (fun X : ℝ =>
      D * ((Real.log X) ^ m / Real.exp ((c_2 / 2) * (Real.log X) ^ (η / 2)))) atTop (𝓝 0) := by
    have h := log_pow_div_exp_log_rpow_tendsto_zero (c := c_2 / 2) (α := η / 2)
      (by linarith) (by linarith) m
    simpa only [mul_zero] using (tendsto_const_nhds (x := D)).mul h
  let K_p : ℝ := (k : ℝ) * Real.log p_val + 1
  have hKp_pos : 0 < K_p := by
    have : 0 ≤ (k : ℝ) * Real.log p_val := mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hp)
    linarith
  have hpow_top : Tendsto (fun X : ℝ => (Real.log X) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < η / 2)).comp Real.tendsto_log_atTop
  refine squeeze_zero' ?_ ?_ hmain
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    have hlog1 : 1 < Real.log X := by
      have h := Real.log_lt_log (Real.exp_pos 1) hX; rwa [Real.log_exp] at h
    have hT_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hlog1.le
    have hp_pos : 0 < p_val := by linarith
    positivity
  · filter_upwards [eventually_gt_atTop (Real.exp 1),
      (hT2_div.comp Real.tendsto_log_atTop).eventually (Iio_mem_nhds (by positivity : 0 < c_2 / (4 * K_p))),
      hpow_top.eventually (eventually_ge_atTop (4 * K_p * |C_0| / c_2))] with X hX hT2_small hpow_big
    let T := Real.log (Real.log X)
    dsimp only
    have hlog1 : 1 < Real.log X := by
      have h := Real.log_lt_log (Real.exp_pos 1) hX; rwa [Real.log_exp] at h
    have hlogX_pos : 0 < Real.log X := by linarith
    have hT_nn : 0 ≤ T := Real.log_nonneg hlog1.le
    have hT_le_logX : T ≤ Real.log X := by
      have h := Real.log_le_sub_one_of_pos hlogX_pos; linarith
    have hp_pos : 0 < p_val := by linarith
    have hlogp_nn : 0 ≤ Real.log p_val := Real.log_nonneg hp
    -- Bound the exponent `k * (T^2 + C_0) * log p_val ≤ (c_2 / 2) * (log X)^(η / 2)`.
    have hexp_le : (k : ℝ) * (T ^ 2 + C_0) * Real.log p_val ≤
        (c_2 / 2) * (Real.log X) ^ (η / 2) := by
      have h1 : T ^ 2 ≤ (c_2 / (4 * K_p)) * (Real.log X) ^ (η / 2) :=
        ((div_lt_iff₀ (Real.rpow_pos_of_pos hlogX_pos (η / 2))).mp hT2_small).le
      have h2 : K_p * T ^ 2 ≤ (c_2 / 4) * (Real.log X) ^ (η / 2) := by
        calc K_p * T ^ 2 ≤ K_p * ((c_2 / (4 * K_p)) * (Real.log X) ^ (η / 2)) :=
              mul_le_mul_of_nonneg_left h1 hKp_pos.le
          _ = (c_2 / 4) * (Real.log X) ^ (η / 2) := by field_simp [hKp_pos.ne']
      have h3 : K_p * |C_0| ≤ (c_2 / 4) * (Real.log X) ^ (η / 2) := by
        have h := (div_le_iff₀ hc2).mp hpow_big
        linarith
      have h4 : (k : ℝ) * Real.log p_val ≤ K_p := by dsimp only [K_p]; linarith
      have h5 : (k : ℝ) * (T ^ 2 + C_0) * Real.log p_val ≤ K_p * T ^ 2 + K_p * |C_0| := by
        have ha : (k : ℝ) * Real.log p_val * T ^ 2 ≤ K_p * T ^ 2 :=
          mul_le_mul_of_nonneg_right h4 (sq_nonneg T)
        have hb : (k : ℝ) * Real.log p_val * C_0 ≤ K_p * |C_0| := by
          calc (k : ℝ) * Real.log p_val * C_0
              ≤ (k : ℝ) * Real.log p_val * |C_0| :=
                mul_le_mul_of_nonneg_left (le_abs_self C_0) (mul_nonneg (Nat.cast_nonneg k) hlogp_nn)
            _ ≤ K_p * |C_0| := mul_le_mul_of_nonneg_right h4 (abs_nonneg C_0)
        linarith
      linarith
    have hcomb :
        p_val ^ ((k : ℝ) * (T ^ 2 + C_0)) * Real.exp (-c_2 * (Real.log X) ^ (η / 2)) ≤
          1 / Real.exp ((c_2 / 2) * (Real.log X) ^ (η / 2)) := by
      rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_add, one_div, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      linarith [show Real.log p_val * ((k : ℝ) * (T ^ 2 + C_0)) =
          (k : ℝ) * (T ^ 2 + C_0) * Real.log p_val by ring]
    have hTm_le : T ^ m ≤ (Real.log X) ^ m := pow_le_pow_left₀ hT_nn hT_le_logX m
    calc D * p_val ^ ((k : ℝ) * (T ^ 2 + C_0)) *
            Real.exp (-c_2 * (Real.log X) ^ (η / 2)) * T ^ m
        = D * (p_val ^ ((k : ℝ) * (T ^ 2 + C_0)) *
            Real.exp (-c_2 * (Real.log X) ^ (η / 2))) * T ^ m := by ring
      _ ≤ D * (1 / Real.exp ((c_2 / 2) * (Real.log X) ^ (η / 2))) * (Real.log X) ^ m := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hcomb hD.le) hTm_le
            (pow_nonneg hT_nn m) (by positivity)
      _ = D * ((Real.log X) ^ m / Real.exp ((c_2 / 2) * (Real.log X) ^ (η / 2))) := by ring

/-- **`abelian.tex` `#L312-L315`, `rankanalytic.tex` `#L177-L180` (higher-residue-degree and support-prime error absorption):**
For `η > 0`, `C_1 ≥ 0`, uniformly over all `H ∈ [exp ((log X)^η), X]` with interval ratio
`ρ = (log X)⁻¹ ^ 2` and interval prime-count scale `N_int = H * ρ / log H`:
both `√H / N_int` and `(C_1 * log X) / N_int` are bounded by an explicit `O(exp (-c * (log X)^η))`
rate tending to `0` (hence absorbed into `O(exp (-c_2 * (log X)^(η / 2)))`). -/
theorem interval_higher_deg_and_support_errors_tendsto_zero {η C_1 : ℝ} (hη : 0 < η) (hC1 : 0 ≤ C_1) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ X : ℝ in atTop,
      let ρ := (Real.log X)⁻¹ ^ 2
      ∀ H : ℝ, Real.exp ((Real.log X) ^ η) ≤ H → H ≤ X →
        let N_int := H * ρ / Real.log H
        Real.sqrt H / N_int ≤ E X ∧ (C_1 * Real.log X) / N_int ≤ E X := by
  let E : ℝ → ℝ := fun X =>
    ((Real.log X) ^ 3 + C_1 * (Real.log X) ^ 4) / Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ η)
  have hE_zero : Tendsto E atTop (𝓝 0) := by
    have h3 := log_pow_div_exp_log_rpow_tendsto_zero (c := 1 / 2) (α := η) (by norm_num) hη 3
    have h4 := log_pow_div_exp_log_rpow_tendsto_zero (c := 1 / 2) (α := η) (by norm_num) hη 4
    have h := h3.add ((tendsto_const_nhds (x := C_1)).mul h4)
    rw [mul_zero, add_zero] at h
    refine h.congr fun X => ?_
    dsimp only [E]; ring
  refine ⟨E, hE_zero, ?_⟩
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX_e
  intro ρ H hH_lo hH_hi N_int
  have hX_pos : 0 < X := lt_trans (Real.exp_pos 1) hX_e
  have hX_gt1 : 1 < X := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hX_e
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  have hH_pos : 0 < H := lt_of_lt_of_le (Real.exp_pos _) hH_lo
  have hlogH_pos : 0 < Real.log H := by
    have h := Real.log_le_log (Real.exp_pos _) hH_lo
    rw [Real.log_exp] at h
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hlogX_pos η) h
  have hlogH_le : Real.log H ≤ Real.log X := Real.log_le_log hH_pos hH_hi
  have hsqrtH_ge : Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ η) ≤ Real.sqrt H := by
    calc Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ η)
        = Real.sqrt (Real.exp ((Real.log X) ^ η)) := by
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_div]; congr 1; ring
      _ ≤ Real.sqrt H := Real.sqrt_le_sqrt hH_lo
  have hH_ge_half : Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ η) ≤ H := by
    calc Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ η)
        ≤ Real.exp ((Real.log X) ^ η) := Real.exp_le_exp.mpr (by nlinarith [Real.rpow_pos_of_pos hlogX_pos η])
      _ ≤ H := hH_lo
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  constructor
  · -- `√H / N_int = log H / (ρ * √H) ≤ (log X)^3 / exp((1/2) * (log X)^η) ≤ E X`.
    have hEq : Real.sqrt H / N_int = Real.log H * (Real.log X) ^ 2 / Real.sqrt H := by
      dsimp only [N_int, ρ]
      have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_pos.le
      have hsh_ne : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH_pos).ne'
      rw [inv_pow]
      field_simp [hH_pos.ne', hlogH_pos.ne', hlogX_pos.ne', hsh_ne]
      nlinarith
    rw [hEq]
    have hnum : Real.log H * (Real.log X) ^ 2 ≤ (Real.log X) ^ 3 := by
      calc Real.log H * (Real.log X) ^ 2 ≤ Real.log X * (Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_right hlogH_le (sq_nonneg _)
        _ = (Real.log X) ^ 3 := by ring
    calc Real.log H * (Real.log X) ^ 2 / Real.sqrt H
        ≤ (Real.log X) ^ 3 / Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ η) :=
          div_le_div₀ (by positivity) hnum (Real.exp_pos _) hsqrtH_ge
      _ ≤ E X := by
          dsimp only [E]
          refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [show 0 ≤ C_1 * (Real.log X) ^ 4 by positivity]
  · -- `(C_1 * log X) / N_int = C_1 * log X * log H * (log X)^2 / H ≤ C_1 * (log X)^4 / exp((1/2) * (log X)^η) ≤ E X`.
    have hEq : (C_1 * Real.log X) / N_int = C_1 * Real.log H * (Real.log X) ^ 3 / H := by
      dsimp only [N_int, ρ]
      rw [inv_pow]
      field_simp [hH_pos.ne', hlogH_pos.ne', hlogX_pos.ne']
    rw [hEq]
    have hnum : C_1 * Real.log H * (Real.log X) ^ 3 ≤ C_1 * (Real.log X) ^ 4 := by
      calc C_1 * Real.log H * (Real.log X) ^ 3
          ≤ C_1 * Real.log X * (Real.log X) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogH_le hC1) (by positivity)
        _ = C_1 * (Real.log X) ^ 4 := by ring
    calc C_1 * Real.log H * (Real.log X) ^ 3 / H
        ≤ (C_1 * (Real.log X) ^ 4) / Real.exp ((1 / 2 : ℝ) * (Real.log X) ^ η) :=
          div_le_div₀ (by positivity) hnum (Real.exp_pos _) hH_ge_half
      _ ≤ E X := by
          dsimp only [E]
          refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [show 0 ≤ (Real.log X) ^ 3 by positivity]

end LOSEndpointAndIntervalErrors

end ECPoints.Conductor

#print axioms ECPoints.Conductor.weight_div_le_rpow_neg
#print axioms ECPoints.Conductor.divProb_le_rpow_neg
#print axioms ECPoints.Conductor.divProb_le_rpow_neg_one_third
#print axioms ECPoints.Conductor.weighted_pair_div_le_cauchy_schwarz
#print axioms ECPoints.Conductor.two_copy_div_le_rpow_neg_one_third
#print axioms ECPoints.Conductor.dyadic_block_bad_field_sum_le
#print axioms ECPoints.Conductor.bad_field_event_weight_le_dyadic_tsum
#print axioms ECPoints.Conductor.two_copy_bad_field_prob_tendsto_zero
#print axioms ECPoints.Conductor.single_copy_bad_field_prob_tendsto_zero
#print axioms ECPoints.Conductor.geomInterval_pairwise_disjoint
#print axioms ECPoints.Conductor.geomInterval_omitted_tail_le
#print axioms ECPoints.Conductor.geomInterval_collision_tendsto_zero
#print axioms ECPoints.Conductor.geomInterval_large_range_collision_tendsto_zero
#print axioms ECPoints.Conductor.los_small_bad_disc_ratio_tendsto_zero
#print axioms ECPoints.Conductor.log_pow_div_exp_log_rpow_tendsto_zero
#print axioms ECPoints.Conductor.los_endpoint_dominates_log_disc_pow
#print axioms ECPoints.Conductor.fourier_denom_absorbs_exp_error
#print axioms ECPoints.Conductor.interval_higher_deg_and_support_errors_tendsto_zero
