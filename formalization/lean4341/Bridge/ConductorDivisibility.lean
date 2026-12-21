import Bridge.ConductorDirichlet

/-!
# Scalar `D_sum` divisibility estimates for the squarefree weighted conductor law

Formalizes `abelian.tex` §1.2 `eq:abelian-div` and the paragraph following it
(`#L197-L205`), for any finite nontrivial group `G` and any fixed excluded prime set
`S : PrimeSet`:

1. **Exact divisibility factorization (`D_div_sum_eq_mul_D_coprime_sum`):**
   For every `r : ℕ` and `0 ≤ X`,
   `D_div_sum G S r X = conductorWeight G S r * D_coprime_sum G S r (X / r)`.
2. **Uniform upper bound (`divProb_le_const_mul`, `abelian.tex` `eq:abelian-div`):**
   There exists `C > 0` (depending only on `G` and `S`) such that eventually as `X → ∞`,
   for every `r : ℕ`,
   `divProb G S X r ≤ C * (conductorWeight G S r / r)`.
3. **Uniform relative asymptotic for growing moduli (`divProb_uniform_asymptotic_general`):**
   For every `ε > 0`, there exist `δ > 0` and `X₀` such that for all `X ≥ X₀` and all `r ≥ 1`
   with `log r ≤ δ * log X` and `∑_{q ∣ r} 1 / q ≤ δ`,
   `|divProb G S X r - conductorWeight G S r / r| ≤ ε * (conductorWeight G S r / r)`.
4. **Specializations for one or two growing primes (`log r = o(log X)`):**
   - `divProb_prime_uniform_asymptotic` & `divProb_two_primes_uniform_asymptotic`
   - `divProb_prime_tendsto_rel` & `divProb_two_primes_tendsto_rel`
   - `divProb_prime_central_range` & `divProb_two_primes_central_range` (for primes in
     `[T, X ^ (1 / T)]`, `T = log (log X)`).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology
open scoped BigOperators Classical

/-! ## 1. Scalar conductor weight, divisibility sum, and coprime cofactor sum -/

section BasicDefs

variable (G : Type*) [Group G] [Fintype G]

/-- The squarefree multiplicative weight `w_G(m)` associated to `(G, S)`. -/
abbrev conductorWeight (S : PrimeSet) (m : ℕ) : ℝ :=
  sqfreeMult (fun q => (localWeight G S q : ℝ)) m

/-- Weighted sum of conductors `1 ≤ m ≤ X` divisible by `r`. -/
def D_div_sum (S : PrimeSet) (r : ℕ) (X : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m => r ∣ m), conductorWeight G S m

/-- Weighted sum of conductors `1 ≤ k ≤ y` coprime to `r`. -/
def D_coprime_sum (S : PrimeSet) (r : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun k => Nat.Coprime r k), conductorWeight G S k

/-- Probability of divisibility by `r` under the squarefree weighted law on `[1, X]`. -/
def divProb (S : PrimeSet) (X : ℝ) (r : ℕ) : ℝ :=
  D_div_sum G S r X / D_sum G S X

lemma localWeight_le_card_sub_one (S : PrimeSet) (q : Nat.Primes) :
    localWeight G S q ≤ Fintype.card G - 1 := by
  unfold localWeight
  split_ifs
  · exact Nat.zero_le _
  · rw [← sum_totient_cyclicSubgroups G]
    refine Finset.sum_le_sum fun C _ => ?_
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _

lemma conductorWeight_nonneg (S : PrimeSet) (m : ℕ) :
    0 ≤ conductorWeight G S m :=
  sqfreeMult_nonneg (fun _ => Nat.cast_nonneg _) m

lemma conductorWeight_zero (S : PrimeSet) :
    conductorWeight G S 0 = 0 :=
  sqfreeMult_zero _

lemma conductorWeight_one (S : PrimeSet) :
    conductorWeight G S 1 = 1 :=
  sqfreeMult_one _

lemma conductorWeight_of_not_squarefree (S : PrimeSet) {m : ℕ} (hm : ¬ Squarefree m) :
    conductorWeight G S m = 0 := by
  simp [conductorWeight, sqfreeMult, hm]

lemma conductorWeight_prime (S : PrimeSet) (q : Nat.Primes) :
    conductorWeight G S q.val = (localWeight G S q : ℝ) := by
  have hndvd : ¬ q.val ∣ 1 := by
    intro h
    exact q.property.not_isUnit (isUnit_iff_dvd_one.mpr h)
  have h := sqfreeMult_mul_prime (f := fun r => (localWeight G S r : ℝ)) (q := q) (k := 1) hndvd
  simpa [conductorWeight, sqfreeMult_one] using h

lemma conductorWeight_two_primes (S : PrimeSet) {q₁ q₂ : Nat.Primes} (hne : q₁ ≠ q₂) :
    conductorWeight G S (q₁.val * q₂.val) =
      (localWeight G S q₁ : ℝ) * (localWeight G S q₂ : ℝ) := by
  have hcop : Nat.Coprime q₁.val q₂.val :=
    (Nat.coprime_primes q₁.property q₂.property).mpr (fun h => hne (Subtype.ext h))
  have hmul := (isMult_sqfreeMult (fun q => (localWeight G S q : ℝ))).mul q₁.val q₂.val hcop
  rw [conductorWeight, hmul, ← conductorWeight_prime G S q₁, ← conductorWeight_prime G S q₂]

lemma D_sum_nonneg (S : PrimeSet) (X : ℝ) : 0 ≤ D_sum G S X :=
  Finset.sum_nonneg fun m _ => conductorWeight_nonneg G S m

lemma D_sum_mono (S : PrimeSet) {x y : ℝ} (hxy : x ≤ y) :
    D_sum G S x ≤ D_sum G S y := by
  unfold D_sum
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)) ?_
  intro m _ _
  exact conductorWeight_nonneg G S m

lemma D_sum_eq_zero_of_lt_one (S : PrimeSet) {y : ℝ} (hy : y < 1) :
    D_sum G S y = 0 := by
  have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy
  simp [D_sum, hfl]

lemma D_coprime_sum_nonneg (S : PrimeSet) (r : ℕ) (y : ℝ) :
    0 ≤ D_coprime_sum G S r y :=
  Finset.sum_nonneg fun k _ => conductorWeight_nonneg G S k

lemma D_coprime_sum_le_D_sum (S : PrimeSet) (r : ℕ) (y : ℝ) :
    D_coprime_sum G S r y ≤ D_sum G S y :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
    conductorWeight_nonneg G S _

lemma D_div_sum_nonneg (S : PrimeSet) (r : ℕ) (X : ℝ) :
    0 ≤ D_div_sum G S r X :=
  Finset.sum_nonneg fun m _ => conductorWeight_nonneg G S m

lemma D_div_sum_le_D_sum (S : PrimeSet) (r : ℕ) (X : ℝ) :
    D_div_sum G S r X ≤ D_sum G S X :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
    conductorWeight_nonneg G S _

lemma divProb_nonneg (S : PrimeSet) (X : ℝ) (r : ℕ) :
    0 ≤ divProb G S X r :=
  div_nonneg (D_div_sum_nonneg G S r X) (D_sum_nonneg G S X)

lemma divProb_le_one (S : PrimeSet) {X : ℝ} (hX : 0 < D_sum G S X) (r : ℕ) :
    divProb G S X r ≤ 1 :=
  (div_le_one hX).mpr (D_div_sum_le_D_sum G S r X)

/-- Exact multiplicative factorization of the divisibility sum for every `r : ℕ` and `X ≥ 0`:
`D_div_sum G S r X = w_G(r) * D_coprime_sum G S r (X / r)`. -/
theorem D_div_sum_eq_mul_D_coprime_sum (S : PrimeSet) (r : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    D_div_sum G S r X = conductorWeight G S r * D_coprime_sum G S r (X / (r : ℝ)) := by
  by_cases hsq : Squarefree r
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hsq.ne_zero
    have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have hfloor : ∀ k : ℕ, k ≤ ⌊X / (r : ℝ)⌋₊ ↔ r * k ≤ ⌊X⌋₊ := by
      intro k
      rw [Nat.le_floor_iff (div_nonneg hX hr_posR.le), Nat.le_floor_iff hX,
          le_div_iff₀ hr_posR, mul_comm (k : ℝ)]
      norm_cast
    unfold D_div_sum D_coprime_sum
    rw [Finset.mul_sum]
    -- Drop non-coprime multiples `m = r * k`, which are not squarefree and hence have weight `0`.
    have hdrop :
        ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m => r ∣ m), conductorWeight G S m =
        ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m => r ∣ m ∧ Nat.Coprime r (m / r)),
          conductorWeight G S m := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, hm.2.1⟩
      · intro m hm hnot
        simp only [Finset.mem_filter] at hm hnot
        have hncop : ¬ Nat.Coprime r (m / r) := fun hcop => hnot ⟨hm.1, hm.2, hcop⟩
        have hnsq : ¬ Squarefree m := by
          intro hsqm
          have hm_eq : r * (m / r) = m := Nat.mul_div_cancel' hm.2
          rw [← hm_eq, Nat.squarefree_mul_iff] at hsqm
          exact hncop hsqm.1
        exact conductorWeight_of_not_squarefree G S hnsq
    rw [hdrop]
    symm
    refine Finset.sum_bij (fun k _ => r * k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hr_pos.ne' (by omega)),
        (hfloor k).mp hk.1.2⟩, dvd_mul_right r k, ?_⟩
      rw [Nat.mul_div_cancel_left k hr_pos]
      exact hk.2
    · intro k₁ _ k₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hr_pos heq
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨k, rfl⟩ := hm.2.1
      have hcop : Nat.Coprime r k := by
        simpa [Nat.mul_div_cancel_left k hr_pos] using hm.2.2
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (fun hk0 => by simp [hk0] at hm),
        (hfloor k).mpr hm.1.2⟩, hcop⟩
    · intro k hk
      have hcop : Nat.Coprime r k := (Finset.mem_filter.mp hk).2
      exact ((isMult_sqfreeMult (fun q => (localWeight G S q : ℝ))).mul r k hcop).symm
  · -- `¬ Squarefree r`: both sides vanish identically.
    rw [conductorWeight_of_not_squarefree G S hsq, zero_mul]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hrdvd : r ∣ m := (Finset.mem_filter.mp hm).2
    have hnsq : ¬ Squarefree m := fun hsqm => hsq (hsqm.squarefree_of_dvd hrdvd)
    exact conductorWeight_of_not_squarefree G S hnsq

/-- Union bound on the complement of `D_coprime_sum`: for `1 ≤ r`,
`D_sum G S y - D_coprime_sum G S r y ≤ ∑ q ∈ r.primeFactors, D_div_sum G S q y`. -/
theorem D_sum_sub_D_coprime_sum_le (S : PrimeSet) {r : ℕ} (hr : 1 ≤ r) (y : ℝ) :
    D_sum G S y - D_coprime_sum G S r y ≤
      ∑ q ∈ r.primeFactors, D_div_sum G S q y := by
  have hsplit : D_sum G S y - D_coprime_sum G S r y =
      ∑ k ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun k => ¬ Nat.Coprime r k), conductorWeight G S k := by
    unfold D_sum D_coprime_sum
    have h := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊y⌋₊) (fun k => Nat.Coprime r k)
      (f := conductorWeight G S)
    linarith
  rw [hsplit]
  have hsub :
      (Finset.Icc 1 ⌊y⌋₊).filter (fun k => ¬ Nat.Coprime r k) ⊆
        r.primeFactors.biUnion (fun q => (Finset.Icc 1 ⌊y⌋₊).filter (fun k => q ∣ k)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hk ⊢
    have hgcd_ne1 : Nat.gcd r k ≠ 1 := hk.2
    obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hgcd_ne1
    have hqr : q ∣ r := hqdvd.trans (Nat.gcd_dvd_left r k)
    have hqk : q ∣ k := hqdvd.trans (Nat.gcd_dvd_right r k)
    refine ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqr, (by omega : r ≠ 0)⟩, hk.1, hqk⟩
  calc
    ∑ k ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun k => ¬ Nat.Coprime r k), conductorWeight G S k
      ≤ ∑ k ∈ r.primeFactors.biUnion (fun q => (Finset.Icc 1 ⌊y⌋₊).filter (fun k => q ∣ k)),
          conductorWeight G S k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => conductorWeight_nonneg G S _
    _ ≤ ∑ q ∈ r.primeFactors, D_div_sum G S q y := by
        have hbi : ∀ s : Finset ℕ,
            ∑ k ∈ s.biUnion (fun q => (Finset.Icc 1 ⌊y⌋₊).filter (fun k => q ∣ k)),
              conductorWeight G S k ≤ ∑ q ∈ s, D_div_sum G S q y := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t hat ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hat]
            have hui := Finset.sum_union_inter
              (s₁ := (Finset.Icc 1 ⌊y⌋₊).filter (fun k => a ∣ k))
              (s₂ := t.biUnion (fun q => (Finset.Icc 1 ⌊y⌋₊).filter (fun k => q ∣ k)))
              (f := conductorWeight G S)
            have hinter : 0 ≤ ∑ k ∈ ((Finset.Icc 1 ⌊y⌋₊).filter (fun k => a ∣ k)) ∩
                t.biUnion (fun q => (Finset.Icc 1 ⌊y⌋₊).filter (fun k => q ∣ k)),
                conductorWeight G S k :=
              Finset.sum_nonneg fun _ _ => conductorWeight_nonneg G S _
            change ∑ k ∈ ((Finset.Icc 1 ⌊y⌋₊).filter (fun k => a ∣ k)) ∪
                t.biUnion (fun q => (Finset.Icc 1 ⌊y⌋₊).filter (fun k => q ∣ k)),
                conductorWeight G S k ≤
              (∑ k ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun k => a ∣ k), conductorWeight G S k) +
                ∑ q ∈ t, D_div_sum G S q y
            linarith
        exact hbi r.primeFactors

end BasicDefs

/-! ## 2. Uniform upper bound `P(r ∣ m) ≤ C * w_G(r) / r` (`abelian.tex` `eq:abelian-div`) -/

section UpperBound

variable (G : Type*) [Group G] [Fintype G] [Nontrivial G]

/-- From `exists_hasLogPowerAsymptotic_D_sum`, obtain simultaneous uniform lower/upper
envelope constants valid for all `X ≥ X₀` and all `0 ≤ y ≤ X`. -/
lemma exists_D_sum_envelope (S : PrimeSet) :
    ∃ c B X₀ : ℝ, 0 < c ∧ 0 < B ∧ Real.exp 1 ≤ X₀ ∧
      (∀ X : ℝ, X₀ ≤ X → (c / 2) * X * (Real.log X) ^ (tau G - 1) ≤ D_sum G S X) ∧
      (∀ X : ℝ, X₀ ≤ X → ∀ y : ℝ, 0 ≤ y → y ≤ X →
        D_sum G S y ≤ B * y * (Real.log X) ^ (tau G - 1)) := by
  obtain ⟨c, hc_pos, hlim⟩ := exists_hasLogPowerAsymptotic_D_sum G S
  have hmem : Set.Ioo (c / 2) (2 * c) ∈ 𝓝 c :=
    Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp (hlim.eventually hmem)
  let Y₀ : ℝ := max Y₁ (Real.exp 1)
  have hY₀_ge_e : Real.exp 1 ≤ Y₀ := le_max_right _ _
  have hY₀_gt1 : 1 < Y₀ := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hY₀_ge_e
  let B : ℝ := max (2 * c) (D_sum G S Y₀)
  have hB_pos : 0 < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨c, B, Y₀, hc_pos, hB_pos, hY₀_ge_e, ?_, ?_⟩
  · intro X hX
    have hXY₁ : Y₁ ≤ X := (le_max_left Y₁ (Real.exp 1)).trans hX
    have hX1 : 1 < X := lt_of_lt_of_le hY₀_gt1 hX
    have hlogX : 0 < Real.log X := Real.log_pos hX1
    have hden : 0 < X * (Real.log X) ^ (tau G - 1) := by positivity
    have hlo := (hY₁ X hXY₁).1.le
    rw [le_div_iff₀ hden] at hlo
    linarith
  · intro X hX y hy0 hyX
    have hlogX_ge1 : 1 ≤ Real.log X := by
      have h := Real.log_le_log (Real.exp_pos 1) (hY₀_ge_e.trans hX)
      rwa [Real.log_exp] at h
    have hlogX_pow_ge1 : 1 ≤ (Real.log X) ^ (tau G - 1) :=
      one_le_pow₀ hlogX_ge1
    by_cases hy1 : y < 1
    · rw [D_sum_eq_zero_of_lt_one G S hy1]
      have hlogX_pow_nn : 0 ≤ (Real.log X) ^ (tau G - 1) := by linarith
      positivity
    · push Not at hy1
      by_cases hyY₀ : y < Y₀
      · have hle1 : D_sum G S y ≤ D_sum G S Y₀ := D_sum_mono G S hyY₀.le
        have hle2 : D_sum G S Y₀ ≤ B := le_max_right _ _
        have hprod : 1 ≤ y * (Real.log X) ^ (tau G - 1) :=
          one_le_mul_of_one_le_of_one_le hy1 hlogX_pow_ge1
        calc D_sum G S y ≤ B := hle1.trans hle2
          _ = B * 1 := (mul_one B).symm
          _ ≤ B * (y * (Real.log X) ^ (tau G - 1)) := mul_le_mul_of_nonneg_left hprod hB_pos.le
          _ = B * y * (Real.log X) ^ (tau G - 1) := by ring
      · push Not at hyY₀
        have hyY₁ : Y₁ ≤ y := (le_max_left Y₁ (Real.exp 1)).trans hyY₀
        have hy_gt1 : 1 < y := lt_of_lt_of_le hY₀_gt1 hyY₀
        have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
        have hden : 0 < y * (Real.log y) ^ (tau G - 1) := by positivity
        have hhi := (hY₁ y hyY₁).2.le
        rw [div_le_iff₀ hden] at hhi
        have hlog_le : Real.log y ≤ Real.log X := Real.log_le_log (by linarith) hyX
        have hpow_le : (Real.log y) ^ (tau G - 1) ≤ (Real.log X) ^ (tau G - 1) :=
          pow_le_pow_left₀ hlogy_pos.le hlog_le (tau G - 1)
        calc D_sum G S y
            ≤ 2 * c * (y * (Real.log y) ^ (tau G - 1)) := hhi
          _ ≤ B * (y * (Real.log y) ^ (tau G - 1)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hden.le
          _ ≤ B * (y * (Real.log X) ^ (tau G - 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hy0) hB_pos.le
          _ = B * y * (Real.log X) ^ (tau G - 1) := by ring

/-- **`abelian.tex` `eq:abelian-div` (uniform upper bound):**
For every finite nontrivial group `G` and every fixed excluded prime set `S : PrimeSet`,
there exists `C > 0` such that for all sufficiently large `X` and EVERY `r : ℕ`,
`divProb G S X r ≤ C * (conductorWeight G S r / r)`. -/
theorem divProb_le_const_mul (S : PrimeSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ r : ℕ,
      divProb G S X r ≤ C * (conductorWeight G S r / (r : ℝ)) := by
  obtain ⟨c, B, X₀, hc_pos, hB_pos, hX₀_e, hlo, hhi⟩ := exists_D_sum_envelope G S
  refine ⟨2 * B / c, by positivity, eventually_atTop.mpr ⟨X₀, fun X hX r => ?_⟩⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_e.trans hX)
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) (hX₀_e.trans hX)
    rwa [Real.log_exp] at h
  have hlogX_pow_pos : 0 < (Real.log X) ^ (tau G - 1) := pow_pos (by linarith) _
  have hDX_lo : (c / 2) * X * (Real.log X) ^ (tau G - 1) ≤ D_sum G S X := hlo X hX
  have hDX_pos : 0 < D_sum G S X := lt_of_lt_of_le (by positivity) hDX_lo
  by_cases hr0 : r = 0
  · subst hr0
    have hzero : (Finset.Icc 1 ⌊X⌋₊).filter (fun m => 0 ∣ m) = ∅ := by
      ext m; simp; omega
    unfold divProb D_div_sum
    rw [hzero]
    simp [conductorWeight_zero]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr_pos
    have hr_posR : (0 : ℝ) < (r : ℝ) := by linarith
    have hy0 : 0 ≤ X / (r : ℝ) := div_nonneg hX_pos.le hr_posR.le
    have hyX : X / (r : ℝ) ≤ X := div_le_self hX_pos.le hr_ge1
    have hcop_le : D_coprime_sum G S r (X / (r : ℝ)) ≤
        B * (X / (r : ℝ)) * (Real.log X) ^ (tau G - 1) :=
      (D_coprime_sum_le_D_sum G S r (X / (r : ℝ))).trans (hhi X hX (X / (r : ℝ)) hy0 hyX)
    have hnum_le : D_div_sum G S r X ≤
        conductorWeight G S r * (B * (X / (r : ℝ)) * (Real.log X) ^ (tau G - 1)) := by
      rw [D_div_sum_eq_mul_D_coprime_sum G S r hX_pos.le]
      exact mul_le_mul_of_nonneg_left hcop_le (conductorWeight_nonneg G S r)
    have hden_pos : 0 < (c / 2) * X * (Real.log X) ^ (tau G - 1) := by positivity
    calc divProb G S X r
        = D_div_sum G S r X / D_sum G S X := rfl
      _ ≤ (conductorWeight G S r * (B * (X / (r : ℝ)) * (Real.log X) ^ (tau G - 1))) /
            D_sum G S X := div_le_div_of_nonneg_right hnum_le hDX_pos.le
      _ ≤ (conductorWeight G S r * (B * (X / (r : ℝ)) * (Real.log X) ^ (tau G - 1))) /
            ((c / 2) * X * (Real.log X) ^ (tau G - 1)) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (conductorWeight_nonneg G S r) (by positivity)) hden_pos hDX_lo
      _ = (2 * B / c) * (conductorWeight G S r / (r : ℝ)) := by
          field_simp [hX_pos.ne', hlogX_pow_pos.ne', hc_pos.ne', hr_posR.ne']

/-- Single-prime specialization of `eq:abelian-div`. -/
theorem divProb_prime_le_const_mul (S : PrimeSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ q : Nat.Primes,
      divProb G S X q.val ≤ C * ((localWeight G S q : ℝ) / (q.val : ℝ)) := by
  obtain ⟨C, hC, hEv⟩ := divProb_le_const_mul G S
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEv] with X hX q
  simpa [conductorWeight_prime G S q] using hX q.val

/-- Two-prime specialization of `eq:abelian-div`. -/
theorem divProb_two_primes_le_const_mul (S : PrimeSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ q₁ q₂ : Nat.Primes, q₁ ≠ q₂ →
      divProb G S X (q₁.val * q₂.val) ≤
        C * (((localWeight G S q₁ : ℝ) * (localWeight G S q₂ : ℝ)) /
          ((q₁.val * q₂.val : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hEv⟩ := divProb_le_const_mul G S
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEv] with X hX q₁ q₂ hne
  simpa [conductorWeight_two_primes G S hne] using hX (q₁.val * q₂.val)

end UpperBound

/-! ## 3. Uniform relative asymptotic for growing primes with `log r = o(log X)` -/

section RelativeAsymptotic

variable (G : Type*) [Group G] [Fintype G] [Nontrivial G]

/-- Quantitative regular-variation estimate: for every `ε > 0`, there exist `δ > 0` and `X₀`
such that for all `X ≥ X₀` and all real `r ≥ 1` with `log r ≤ δ * log X`,
`|D_sum G S (X / r) / D_sum G S X - 1 / r| ≤ ε / r`. -/
theorem D_sum_div_ratio_uniform (S : PrimeSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ X₀ : ℝ, 0 < δ ∧ Real.exp 1 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ r : ℝ, 1 ≤ r → Real.log r ≤ δ * Real.log X →
        |D_sum G S (X / r) / D_sum G S X - 1 / r| ≤ ε / r := by
  obtain ⟨c, hc_pos, hlim⟩ := exists_hasLogPowerAsymptotic_D_sum G S
  let k : ℕ := tau G - 1
  let ε₁ : ℝ := min (1 / 4) (ε / 8)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by linarith)
  have hε₁_le_quarter : ε₁ ≤ 1 / 4 := min_le_left _ _
  have hε₁_le_eps8 : ε₁ ≤ ε / 8 := min_le_right _ _
  have h1mε₁_pos : 0 < 1 - ε₁ := by linarith
  have h1pε₁_pos : 0 < 1 + ε₁ := by linarith
  let δ : ℝ := min (1 / 2) (ε / (4 * ((k : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (4 * ((k : ℝ) + 1)) := min_le_right _ _
  have hmem : Set.Ioo (c * (1 - ε₁)) (c * (1 + ε₁)) ∈ 𝓝 c :=
    Ioo_mem_nhds (by nlinarith) (by nlinarith)
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp (hlim.eventually hmem)
  let Y₀ : ℝ := max Y₁ (Real.exp 1)
  have hY₀_ge_e : Real.exp 1 ≤ Y₀ := le_max_right _ _
  have hY₀_ge_Y₁ : Y₁ ≤ Y₀ := le_max_left _ _
  have hY₀_gt1 : 1 < Y₀ := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hY₀_ge_e
  let X₀ : ℝ := Y₀ ^ 2
  have hX₀_ge_Y₀ : Y₀ ≤ X₀ := by nlinarith
  have hX₀_ge_e : Real.exp 1 ≤ X₀ := hY₀_ge_e.trans hX₀_ge_Y₀
  refine ⟨δ, X₀, hδ_pos, hX₀_ge_e, fun X hX r hr1 hlogr => ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_ge_e.trans hX)
  have hX_gt1 : 1 < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) (hX₀_ge_e.trans hX)
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
  -- Show `Y₀ ≤ X / r`.
  have hlogXr : (1 - δ) * Real.log X ≤ Real.log (X / r) := by
    rw [Real.log_div hX_pos.ne' hr_pos.ne']
    linarith
  have hlogY₀_le : Real.log Y₀ ≤ Real.log (X / r) := by
    have hlogX_ge : 2 * Real.log Y₀ ≤ Real.log X := by
      have h1 : Real.log X₀ ≤ Real.log X := Real.log_le_log (by positivity) hX
      rw [show X₀ = Y₀ ^ 2 from rfl, Real.log_pow] at h1
      simpa using h1
    nlinarith
  have hXr_ge_Y₀ : Y₀ ≤ X / r := by
    by_contra hlt
    push Not at hlt
    have h := Real.log_lt_log (div_pos hX_pos hr_pos) hlt
    linarith
  have hXr_gt1 : 1 < X / r := lt_of_lt_of_le hY₀_gt1 hXr_ge_Y₀
  have hlogXr_pos : 0 < Real.log (X / r) := Real.log_pos hXr_gt1
  have hlogXr_le : Real.log (X / r) ≤ Real.log X :=
    Real.log_le_log (div_pos hX_pos hr_pos) (div_le_self hX_pos.le hr1)
  -- Two-sided bounds on `D_sum G S X` and `D_sum G S (X / r)`.
  have hX_den_pos : 0 < X * (Real.log X) ^ k := by positivity
  have hXr_den_pos : 0 < (X / r) * (Real.log (X / r)) ^ k := by positivity
  have hX_bds := hY₁ X (hY₀_ge_Y₁.trans (hX₀_ge_Y₀.trans hX))
  have hXr_bds := hY₁ (X / r) (hY₀_ge_Y₁.trans hXr_ge_Y₀)
  have hDX_lo : c * (1 - ε₁) * (X * (Real.log X) ^ k) ≤ D_sum G S X := by
    exact (le_div_iff₀ hX_den_pos).mp hX_bds.1.le
  have hDX_hi : D_sum G S X ≤ c * (1 + ε₁) * (X * (Real.log X) ^ k) := by
    exact (div_le_iff₀ hX_den_pos).mp hX_bds.2.le
  have hDXr_lo : c * (1 - ε₁) * ((X / r) * (Real.log (X / r)) ^ k) ≤ D_sum G S (X / r) := by
    exact (le_div_iff₀ hXr_den_pos).mp hXr_bds.1.le
  have hDXr_hi : D_sum G S (X / r) ≤ c * (1 + ε₁) * ((X / r) * (Real.log (X / r)) ^ k) := by
    exact (div_le_iff₀ hXr_den_pos).mp hXr_bds.2.le
  have hDX_pos : 0 < D_sum G S X := lt_of_lt_of_le (by positivity) hDX_lo
  -- Bound the log-power ratio `(log (X / r) / log X)^k ∈ [1 - k * δ, 1]`.
  have hlog_ratio_lo : 1 - δ ≤ Real.log (X / r) / Real.log X :=
    (le_div_iff₀ hlogX_pos).mpr hlogXr
  have hlog_ratio_hi : Real.log (X / r) / Real.log X ≤ 1 :=
    (div_le_one hlogX_pos).mpr hlogXr_le
  have hpow_hi : (Real.log (X / r) / Real.log X) ^ k ≤ 1 :=
    pow_le_one₀ (div_nonneg hlogXr_pos.le hlogX_pos.le) hlog_ratio_hi
  have hpow_lo : 1 - (k : ℝ) * δ ≤ (Real.log (X / r) / Real.log X) ^ k := by
    have hbern : 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k := by
      have h := one_add_mul_le_pow (a := -δ) (by linarith : (-2 : ℝ) ≤ -δ) k
      simpa [sub_eq_add_neg, mul_neg, neg_mul] using h
    exact hbern.trans (pow_le_pow_left₀ (by linarith) hlog_ratio_lo k)
  -- Express `D_sum(X / r) / D_sum(X)` bounds relative to `1 / r`.
  have hratio_hi : D_sum G S (X / r) / D_sum G S X ≤ (1 + ε) / r := by
    have h1 : D_sum G S (X / r) / D_sum G S X ≤
        (c * (1 + ε₁) * ((X / r) * (Real.log (X / r)) ^ k)) /
        (c * (1 - ε₁) * (X * (Real.log X) ^ k)) :=
      div_le_div₀ (by positivity) hDXr_hi (by positivity) hDX_lo
    have h2 :
        (c * (1 + ε₁) * ((X / r) * (Real.log (X / r)) ^ k)) /
        (c * (1 - ε₁) * (X * (Real.log X) ^ k)) =
        ((1 + ε₁) / (1 - ε₁)) * (Real.log (X / r) / Real.log X) ^ k * (1 / r) := by
      rw [div_pow]
      field_simp [hc_pos.ne', hX_pos.ne', hlogX_pos.ne', hr_pos.ne', (by linarith : (1 - ε₁) ≠ 0)]
    have h3 : (1 + ε₁) / (1 - ε₁) ≤ 1 + ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - ε₁)]
      nlinarith
    calc D_sum G S (X / r) / D_sum G S X
        ≤ ((1 + ε₁) / (1 - ε₁)) * (Real.log (X / r) / Real.log X) ^ k * (1 / r) := h2 ▸ h1
      _ ≤ ((1 + ε₁) / (1 - ε₁)) * 1 * (1 / r) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hpow_hi (by positivity)
      _ ≤ (1 + ε) * (1 / r) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (1 + ε) / r := by ring
  have hratio_lo : (1 - ε) / r ≤ D_sum G S (X / r) / D_sum G S X := by
    have h1 :
        (c * (1 - ε₁) * ((X / r) * (Real.log (X / r)) ^ k)) /
        (c * (1 + ε₁) * (X * (Real.log X) ^ k)) ≤
        D_sum G S (X / r) / D_sum G S X :=
      div_le_div₀ (D_sum_nonneg G S _) hDXr_lo hDX_pos hDX_hi
    have h2 :
        (c * (1 - ε₁) * ((X / r) * (Real.log (X / r)) ^ k)) /
        (c * (1 + ε₁) * (X * (Real.log X) ^ k)) =
        ((1 - ε₁) / (1 + ε₁)) * (Real.log (X / r) / Real.log X) ^ k * (1 / r) := by
      rw [div_pow]
      field_simp [hc_pos.ne', hX_pos.ne', hlogX_pos.ne', hr_pos.ne', (by linarith : (1 + ε₁) ≠ 0)]
    have hkd : (k : ℝ) * δ ≤ ε / 4 := by
      have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have hmul : ((k : ℝ) + 1) * δ ≤ ε / 4 := by
        have hpos : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
        have h := (le_div_iff₀ hpos).mp hδ_le_eps
        linarith
      nlinarith
    have hfrac : 1 - 2 * ε₁ ≤ (1 - ε₁) / (1 + ε₁) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + ε₁)]
      nlinarith
    by_cases hε1 : 1 ≤ ε
    · -- If `ε ≥ 1`, then `(1 - ε) / r ≤ 0 ≤ D_sum(X / r) / D_sum(X)`.
      have hneg : (1 - ε) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr_pos.le
      exact hneg.trans (div_nonneg (D_sum_nonneg G S _) hDX_pos.le)
    · push Not at hε1
      have h1mkd_nn : 0 ≤ 1 - (k : ℝ) * δ := by linarith
      calc (1 - ε) / r
          = (1 - ε) * (1 / r) := by ring
        _ ≤ ((1 - ε₁) / (1 + ε₁)) * (1 - (k : ℝ) * δ) * (1 / r) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ ((1 - ε₁) / (1 + ε₁)) * (Real.log (X / r) / Real.log X) ^ k * (1 / r) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hpow_lo (by positivity)
        _ ≤ D_sum G S (X / r) / D_sum G S X := h2 ▸ h1
  rw [abs_le]
  constructor
  · linarith [show (1 - ε) / r - 1 / r = -(ε / r) by ring]
  · linarith [show (1 + ε) / r - 1 / r = ε / r by ring]

/-- Quantitative removal-of-multiples estimate: there exist `C₁ > 0` and `X₁ ≥ e` such that
for all `X ≥ X₁` and all `r ≥ 1`,
`(D_sum G S (X / r) - D_coprime_sum G S r (X / r)) / D_sum G S X ≤ C₁ * (∑_{q ∣ r} 1 / q) / r`. -/
theorem D_sum_sub_D_coprime_div_le (S : PrimeSet) :
    ∃ C₁ X₁ : ℝ, 0 < C₁ ∧ Real.exp 1 ≤ X₁ ∧
      ∀ X : ℝ, X₁ ≤ X → ∀ r : ℕ, 1 ≤ r →
        (D_sum G S (X / (r : ℝ)) - D_coprime_sum G S r (X / (r : ℝ))) / D_sum G S X ≤
          C₁ * (∑ q ∈ r.primeFactors, (1 : ℝ) / (q : ℝ)) / (r : ℝ) := by
  obtain ⟨c, B, X₀, hc_pos, hB_pos, hX₀_e, hlo, hhi⟩ := exists_D_sum_envelope G S
  let C₁ : ℝ := 2 * B * (Fintype.card G : ℝ) / c
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, X₀, hC₁_pos, hX₀_e, fun X hX r hr => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_e.trans hX)
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1) (hX₀_e.trans hX)
    rwa [Real.log_exp] at h
  have hlogX_pow_pos : 0 < (Real.log X) ^ (tau G - 1) := pow_pos (by linarith) _
  have hDX_lo : (c / 2) * X * (Real.log X) ^ (tau G - 1) ≤ D_sum G S X := hlo X hX
  have hDX_pos : 0 < D_sum G S X := lt_of_lt_of_le (by positivity) hDX_lo
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hXr_nn : 0 ≤ X / (r : ℝ) := div_nonneg hX_pos.le hr_pos.le
  -- Bound each prime term `D_div_sum G S q (X / r)` uniformly using `hhi`.
  have hterm : ∀ q ∈ r.primeFactors,
      D_div_sum G S q (X / (r : ℝ)) ≤
        (Fintype.card G : ℝ) * (B * (X / (r : ℝ) / (q : ℝ)) * (Real.log X) ^ (tau G - 1)) := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hqp.pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hy0 : 0 ≤ X / (r : ℝ) / (q : ℝ) := div_nonneg hXr_nn hq_pos.le
    have hyX : X / (r : ℝ) / (q : ℝ) ≤ X :=
      (div_le_self hXr_nn hq_ge1).trans (div_le_self hX_pos.le hr_ge1)
    have hcop_le : D_coprime_sum G S q (X / (r : ℝ) / (q : ℝ)) ≤
        B * (X / (r : ℝ) / (q : ℝ)) * (Real.log X) ^ (tau G - 1) :=
      (D_coprime_sum_le_D_sum G S q _).trans (hhi X hX _ hy0 hyX)
    have hw_le : conductorWeight G S q ≤ (Fintype.card G : ℝ) := by
      have h1 := conductorWeight_prime G S ⟨q, hqp⟩
      change conductorWeight G S q = (localWeight G S ⟨q, hqp⟩ : ℝ) at h1
      rw [h1]
      have h2 : localWeight G S ⟨q, hqp⟩ ≤ Fintype.card G :=
        (localWeight_le_card_sub_one G S ⟨q, hqp⟩).trans (Nat.sub_le _ _)
      exact_mod_cast h2
    rw [D_div_sum_eq_mul_D_coprime_sum G S q hXr_nn]
    exact mul_le_mul hw_le hcop_le (D_coprime_sum_nonneg G S q _) hcard_pos.le
  have hsum_le :
      D_sum G S (X / (r : ℝ)) - D_coprime_sum G S r (X / (r : ℝ)) ≤
        (Fintype.card G : ℝ) * B * (X / (r : ℝ)) * (Real.log X) ^ (tau G - 1) *
          (∑ q ∈ r.primeFactors, (1 : ℝ) / (q : ℝ)) := by
    calc D_sum G S (X / (r : ℝ)) - D_coprime_sum G S r (X / (r : ℝ))
        ≤ ∑ q ∈ r.primeFactors, D_div_sum G S q (X / (r : ℝ)) :=
          D_sum_sub_D_coprime_sum_le G S hr (X / (r : ℝ))
      _ ≤ ∑ q ∈ r.primeFactors,
            (Fintype.card G : ℝ) * (B * (X / (r : ℝ) / (q : ℝ)) * (Real.log X) ^ (tau G - 1)) :=
          Finset.sum_le_sum hterm
      _ = (Fintype.card G : ℝ) * B * (X / (r : ℝ)) * (Real.log X) ^ (tau G - 1) *
            (∑ q ∈ r.primeFactors, (1 : ℝ) / (q : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
  have hden_pos : 0 < (c / 2) * X * (Real.log X) ^ (tau G - 1) := by positivity
  have hsum_nn : 0 ≤ ∑ q ∈ r.primeFactors, (1 : ℝ) / (q : ℝ) :=
    Finset.sum_nonneg fun q _ => by positivity
  calc (D_sum G S (X / (r : ℝ)) - D_coprime_sum G S r (X / (r : ℝ))) / D_sum G S X
      ≤ ((Fintype.card G : ℝ) * B * (X / (r : ℝ)) * (Real.log X) ^ (tau G - 1) *
          (∑ q ∈ r.primeFactors, (1 : ℝ) / (q : ℝ))) / D_sum G S X :=
        div_le_div_of_nonneg_right hsum_le hDX_pos.le
    _ ≤ ((Fintype.card G : ℝ) * B * (X / (r : ℝ)) * (Real.log X) ^ (tau G - 1) *
          (∑ q ∈ r.primeFactors, (1 : ℝ) / (q : ℝ))) /
          ((c / 2) * X * (Real.log X) ^ (tau G - 1)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hDX_lo
    _ = C₁ * (∑ q ∈ r.primeFactors, (1 : ℝ) / (q : ℝ)) / (r : ℝ) := by
        dsimp only [C₁]
        field_simp [hX_pos.ne', hlogX_pow_pos.ne', hc_pos.ne', hr_pos.ne']

/-- **General uniform relative asymptotic:**
For every `ε > 0`, there exist `δ > 0` and `X₀ ≥ e` such that for all `X ≥ X₀` and all `r : ℕ`
with `1 ≤ r`, `log r ≤ δ * log X`, and `∑_{q ∣ r} 1 / q ≤ δ`,
`|divProb G S X r - conductorWeight G S r / r| ≤ ε * (conductorWeight G S r / r)`.
(This holds even if `w_G(r) = 0` or `¬ Squarefree r`.) -/
theorem divProb_uniform_asymptotic_general (S : PrimeSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ X₀ : ℝ, 0 < δ ∧ Real.exp 1 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ r : ℕ, 1 ≤ r →
        Real.log (r : ℝ) ≤ δ * Real.log X →
        (∑ q ∈ r.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ δ →
        |divProb G S X r - conductorWeight G S r / (r : ℝ)| ≤
          ε * (conductorWeight G S r / (r : ℝ)) := by
  obtain ⟨δ₁, X₁, hδ₁_pos, hX₁_e, hrat⟩ := D_sum_div_ratio_uniform G S (ε := ε / 2) (by linarith)
  obtain ⟨C₁, X₂, hC₁_pos, hX₂_e, hrem⟩ := D_sum_sub_D_coprime_div_le G S
  let δ : ℝ := min δ₁ (ε / (2 * C₁))
  let X₀ : ℝ := max X₁ X₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  have hX₀_e : Real.exp 1 ≤ X₀ := hX₁_e.trans (le_max_left _ _)
  refine ⟨δ, X₀, hδ_pos, hX₀_e, fun X hX r hr hlogr hrec => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_e.trans hX)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hlogX_nn : 0 ≤ Real.log X :=
    Real.log_nonneg (le_trans (Real.one_le_exp zero_le_one) (hX₀_e.trans hX))
  have hlogr1 : Real.log (r : ℝ) ≤ δ₁ * Real.log X :=
    hlogr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogX_nn)
  have hrec2 : (∑ q ∈ r.primeFactors, (1 : ℝ) / (q : ℝ)) ≤ ε / (2 * C₁) :=
    hrec.trans (min_le_right _ _)
  have hpiece1 : |D_sum G S (X / (r : ℝ)) / D_sum G S X - 1 / (r : ℝ)| ≤ (ε / 2) / (r : ℝ) :=
    hrat X ((le_max_left _ _).trans hX) (r : ℝ) hr_ge1 hlogr1
  have hpiece2_nn :
      0 ≤ (D_sum G S (X / (r : ℝ)) - D_coprime_sum G S r (X / (r : ℝ))) / D_sum G S X :=
    div_nonneg (sub_nonneg.mpr (D_coprime_sum_le_D_sum G S r _)) (D_sum_nonneg G S X)
  have hpiece2_hi :
      (D_sum G S (X / (r : ℝ)) - D_coprime_sum G S r (X / (r : ℝ))) / D_sum G S X ≤
        (ε / 2) / (r : ℝ) := by
    calc (D_sum G S (X / (r : ℝ)) - D_coprime_sum G S r (X / (r : ℝ))) / D_sum G S X
        ≤ C₁ * (∑ q ∈ r.primeFactors, (1 : ℝ) / (q : ℝ)) / (r : ℝ) :=
          hrem X ((le_max_right _ _).trans hX) r hr
      _ ≤ C₁ * (ε / (2 * C₁)) / (r : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrec2 hC₁_pos.le) hr_pos.le
      _ = (ε / 2) / (r : ℝ) := by field_simp [hC₁_pos.ne']
  have hpiece2 :
      |D_coprime_sum G S r (X / (r : ℝ)) / D_sum G S X - D_sum G S (X / (r : ℝ)) / D_sum G S X| ≤
        (ε / 2) / (r : ℝ) := by
    have heq :
        D_coprime_sum G S r (X / (r : ℝ)) / D_sum G S X -
          D_sum G S (X / (r : ℝ)) / D_sum G S X =
        -((D_sum G S (X / (r : ℝ)) - D_coprime_sum G S r (X / (r : ℝ))) / D_sum G S X) := by
      ring
    rw [heq, abs_neg, abs_of_nonneg hpiece2_nn]
    exact hpiece2_hi
  have hcop_diff : |D_coprime_sum G S r (X / (r : ℝ)) / D_sum G S X - 1 / (r : ℝ)| ≤ ε / (r : ℝ) := by
    have htri := abs_sub_le (D_coprime_sum G S r (X / (r : ℝ)) / D_sum G S X)
      (D_sum G S (X / (r : ℝ)) / D_sum G S X) (1 / (r : ℝ))
    linarith [show (ε / 2) / (r : ℝ) + (ε / 2) / (r : ℝ) = ε / (r : ℝ) by ring]
  have hfact : divProb G S X r - conductorWeight G S r / (r : ℝ) =
      conductorWeight G S r * (D_coprime_sum G S r (X / (r : ℝ)) / D_sum G S X - 1 / (r : ℝ)) := by
    unfold divProb
    rw [D_div_sum_eq_mul_D_coprime_sum G S r hX_pos.le]
    ring
  rw [hfact, abs_mul, abs_of_nonneg (conductorWeight_nonneg G S r)]
  calc conductorWeight G S r * |D_coprime_sum G S r (X / (r : ℝ)) / D_sum G S X - 1 / (r : ℝ)|
      ≤ conductorWeight G S r * (ε / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hcop_diff (conductorWeight_nonneg G S r)
    _ = ε * (conductorWeight G S r / (r : ℝ)) := by ring

/-- **Single growing prime uniform relative asymptotic (`log q = o(log X)`):**
For every `ε > 0`, there exist `M : ℕ`, `δ > 0`, and `X₀ ≥ e` such that for all `X ≥ X₀`
and all primes `q` with `M ≤ q` and `log q ≤ δ * log X`,
`|divProb G S X q - w_G(q) / q| ≤ ε * (w_G(q) / q)`. -/
theorem divProb_prime_uniform_asymptotic (S : PrimeSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (δ X₀ : ℝ), 0 < δ ∧ Real.exp 1 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ q : Nat.Primes, M ≤ q.val →
        Real.log (q.val : ℝ) ≤ δ * Real.log X →
        |divProb G S X q.val - (localWeight G S q : ℝ) / (q.val : ℝ)| ≤
          ε * ((localWeight G S q : ℝ) / (q.val : ℝ)) := by
  obtain ⟨δ, X₀, hδ_pos, hX₀_e, hgen⟩ := divProb_uniform_asymptotic_general G S hε
  let M : ℕ := ⌈1 / δ⌉₊ + 1
  refine ⟨M, δ, X₀, hδ_pos, hX₀_e, fun X hX q hqM hlogq => ?_⟩
  have hrec : (∑ p ∈ q.val.primeFactors, (1 : ℝ) / (p : ℝ)) ≤ δ := by
    rw [q.property.primeFactors, Finset.sum_singleton]
    have hM_ge : 1 / δ ≤ (q.val : ℝ) := by
      have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈1 / δ⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
      have h3 : (M : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast hqM
      linarith
    have hq_pos : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property.pos
    rw [div_le_iff₀ hq_pos]
    have h := (div_le_iff₀ hδ_pos).mp hM_ge
    linarith
  simpa [conductorWeight_prime G S q] using hgen X hX q.val q.property.pos hlogq hrec

/-- **Two distinct growing primes uniform relative asymptotic (`log (q₁ * q₂) = o(log X)`):**
For every `ε > 0`, there exist `M : ℕ`, `δ > 0`, and `X₀ ≥ e` such that for all `X ≥ X₀`
and all distinct primes `q₁ ≠ q₂` with `M ≤ q₁`, `M ≤ q₂`, and `log (q₁ * q₂) ≤ δ * log X`,
`|divProb G S X (q₁ * q₂) - (w_G(q₁) * w_G(q₂)) / (q₁ * q₂)| ≤
  ε * ((w_G(q₁) * w_G(q₂)) / (q₁ * q₂))`. -/
theorem divProb_two_primes_uniform_asymptotic (S : PrimeSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (δ X₀ : ℝ), 0 < δ ∧ Real.exp 1 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ q₁ q₂ : Nat.Primes, q₁ ≠ q₂ →
        M ≤ q₁.val → M ≤ q₂.val →
        Real.log ((q₁.val * q₂.val : ℕ) : ℝ) ≤ δ * Real.log X →
        |divProb G S X (q₁.val * q₂.val) -
          ((localWeight G S q₁ : ℝ) * (localWeight G S q₂ : ℝ)) /
            ((q₁.val * q₂.val : ℕ) : ℝ)| ≤
          ε * (((localWeight G S q₁ : ℝ) * (localWeight G S q₂ : ℝ)) /
            ((q₁.val * q₂.val : ℕ) : ℝ)) := by
  obtain ⟨δ, X₀, hδ_pos, hX₀_e, hgen⟩ := divProb_uniform_asymptotic_general G S hε
  let M : ℕ := ⌈2 / δ⌉₊ + 1
  refine ⟨M, δ, X₀, hδ_pos, hX₀_e, fun X hX q₁ q₂ hne hq₁M hq₂M hlog => ?_⟩
  have hne_val : q₁.val ≠ q₂.val := fun h => hne (Subtype.ext h)
  have hpf : (q₁.val * q₂.val).primeFactors = {q₁.val, q₂.val} := by
    rw [Nat.primeFactors_mul q₁.property.ne_zero q₂.property.ne_zero,
        q₁.property.primeFactors, q₂.property.primeFactors]
    ext p; simp
  have hrec : (∑ p ∈ (q₁.val * q₂.val).primeFactors, (1 : ℝ) / (p : ℝ)) ≤ δ := by
    rw [hpf, Finset.sum_pair hne_val]
    have hM_ge : 2 / δ ≤ (M : ℝ) := by
      have h1 : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈2 / δ⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have h1 : (1 : ℝ) / (q₁.val : ℝ) ≤ δ / 2 := by
      have hq_pos : (0 : ℝ) < (q₁.val : ℝ) := by exact_mod_cast q₁.property.pos
      have hq_ge : 2 / δ ≤ (q₁.val : ℝ) := hM_ge.trans (by exact_mod_cast hq₁M)
      rw [div_le_iff₀ hq_pos]
      have h := (div_le_iff₀ hδ_pos).mp hq_ge
      linarith
    have h2 : (1 : ℝ) / (q₂.val : ℝ) ≤ δ / 2 := by
      have hq_pos : (0 : ℝ) < (q₂.val : ℝ) := by exact_mod_cast q₂.property.pos
      have hq_ge : 2 / δ ≤ (q₂.val : ℝ) := hM_ge.trans (by exact_mod_cast hq₂M)
      rw [div_le_iff₀ hq_pos]
      have h := (div_le_iff₀ hδ_pos).mp hq_ge
      linarith
    linarith
  have hpos : 1 ≤ q₁.val * q₂.val := Nat.mul_pos q₁.property.pos q₂.property.pos
  simpa [conductorWeight_two_primes G S hne] using hgen X hX (q₁.val * q₂.val) hpos hlog hrec

/-- Filter `Tendsto` form for a single growing prime `q(X) → ∞` with `log q(X) / log X → 0`
and positive local weight: `divProb G S X (q X) / (w_G(q X) / q X) → 1`. -/
theorem divProb_prime_tendsto_rel (S : PrimeSet) (q : ℝ → Nat.Primes)
    (hq_top : Tendsto (fun X : ℝ => (q X).val) atTop atTop)
    (hq_log : Tendsto (fun X : ℝ => Real.log ((q X).val : ℝ) / Real.log X) atTop (𝓝 0))
    (hq_pos : ∀ᶠ X : ℝ in atTop, 0 < localWeight G S (q X)) :
    Tendsto (fun X : ℝ =>
      divProb G S X (q X).val / ((localWeight G S (q X) : ℝ) / ((q X).val : ℝ)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, δ, X₀, hδ_pos, hX₀_e, huni⟩ :=
    divProb_prime_uniform_asymptotic G S (ε := ε / 2) (by linarith)
  have hEv1 : ∀ᶠ X : ℝ in atTop, M ≤ (q X).val := hq_top.eventually (eventually_ge_atTop M)
  have hEv2 : ∀ᶠ X : ℝ in atTop, Real.log ((q X).val : ℝ) / Real.log X < δ :=
    hq_log.eventually (Iio_mem_nhds hδ_pos)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop X₀).and (hEv1.and (hEv2.and hq_pos)))
  refine ⟨X₁, fun X hX => ?_⟩
  obtain ⟨hXX₀, hqM, hqlog_lt, hw_pos⟩ := hX₁ X hX
  have hlogX_pos : 0 < Real.log X :=
    Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) (hX₀_e.trans hXX₀))
  have hlogq_le : Real.log ((q X).val : ℝ) ≤ δ * Real.log X :=
    ((div_lt_iff₀ hlogX_pos).mp hqlog_lt).le
  have hbd := huni X hXX₀ (q X) hqM hlogq_le
  have hwq_pos : 0 < (localWeight G S (q X) : ℝ) / ((q X).val : ℝ) :=
    div_pos (Nat.cast_pos.mpr hw_pos) (Nat.cast_pos.mpr (q X).property.pos)
  rw [Real.dist_eq]
  have hdiv :
      |divProb G S X (q X).val / ((localWeight G S (q X) : ℝ) / ((q X).val : ℝ)) - 1| =
      |divProb G S X (q X).val - (localWeight G S (q X) : ℝ) / ((q X).val : ℝ)| /
        ((localWeight G S (q X) : ℝ) / ((q X).val : ℝ)) := by
    calc |divProb G S X (q X).val / ((localWeight G S (q X) : ℝ) / ((q X).val : ℝ)) - 1|
        = |(divProb G S X (q X).val - (localWeight G S (q X) : ℝ) / ((q X).val : ℝ)) /
            ((localWeight G S (q X) : ℝ) / ((q X).val : ℝ))| := by
          rw [sub_div, div_self hwq_pos.ne']
      _ = |divProb G S X (q X).val - (localWeight G S (q X) : ℝ) / ((q X).val : ℝ)| /
            ((localWeight G S (q X) : ℝ) / ((q X).val : ℝ)) := by
          rw [abs_div, abs_of_pos hwq_pos]
  rw [hdiv, div_lt_iff₀ hwq_pos]
  nlinarith

/-- Filter `Tendsto` form for two distinct growing primes `q₁(X), q₂(X) → ∞` with
`log (q₁(X) * q₂(X)) / log X → 0` and positive local weights:
`divProb G S X (q₁ X * q₂ X) / ((w_G(q₁ X) * w_G(q₂ X)) / (q₁ X * q₂ X)) → 1`. -/
theorem divProb_two_primes_tendsto_rel (S : PrimeSet) (q₁ q₂ : ℝ → Nat.Primes)
    (hne : ∀ᶠ X : ℝ in atTop, q₁ X ≠ q₂ X)
    (hq₁_top : Tendsto (fun X : ℝ => (q₁ X).val) atTop atTop)
    (hq₂_top : Tendsto (fun X : ℝ => (q₂ X).val) atTop atTop)
    (hq_log : Tendsto
      (fun X : ℝ => Real.log (((q₁ X).val * (q₂ X).val : ℕ) : ℝ) / Real.log X) atTop (𝓝 0))
    (hq₁_pos : ∀ᶠ X : ℝ in atTop, 0 < localWeight G S (q₁ X))
    (hq₂_pos : ∀ᶠ X : ℝ in atTop, 0 < localWeight G S (q₂ X)) :
    Tendsto (fun X : ℝ =>
      divProb G S X ((q₁ X).val * (q₂ X).val) /
        (((localWeight G S (q₁ X) : ℝ) * (localWeight G S (q₂ X) : ℝ)) /
          (((q₁ X).val * (q₂ X).val : ℕ) : ℝ)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, δ, X₀, hδ_pos, hX₀_e, huni⟩ :=
    divProb_two_primes_uniform_asymptotic G S (ε := ε / 2) (by linarith)
  have hEv1 : ∀ᶠ X : ℝ in atTop, M ≤ (q₁ X).val := hq₁_top.eventually (eventually_ge_atTop M)
  have hEv2 : ∀ᶠ X : ℝ in atTop, M ≤ (q₂ X).val := hq₂_top.eventually (eventually_ge_atTop M)
  have hEv3 : ∀ᶠ X : ℝ in atTop,
      Real.log (((q₁ X).val * (q₂ X).val : ℕ) : ℝ) / Real.log X < δ :=
    hq_log.eventually (Iio_mem_nhds hδ_pos)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop X₀).and (hne.and (hEv1.and (hEv2.and (hEv3.and (hq₁_pos.and hq₂_pos))))))
  refine ⟨X₁, fun X hX => ?_⟩
  obtain ⟨hXX₀, hneX, hq₁M, hq₂M, hlog_lt, hw₁_pos, hw₂_pos⟩ := hX₁ X hX
  have hlogX_pos : 0 < Real.log X :=
    Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) (hX₀_e.trans hXX₀))
  have hlog_le : Real.log (((q₁ X).val * (q₂ X).val : ℕ) : ℝ) ≤ δ * Real.log X :=
    ((div_lt_iff₀ hlogX_pos).mp hlog_lt).le
  have hbd := huni X hXX₀ (q₁ X) (q₂ X) hneX hq₁M hq₂M hlog_le
  have hwq_pos : 0 < ((localWeight G S (q₁ X) : ℝ) * (localWeight G S (q₂ X) : ℝ)) /
      (((q₁ X).val * (q₂ X).val : ℕ) : ℝ) :=
    div_pos (mul_pos (Nat.cast_pos.mpr hw₁_pos) (Nat.cast_pos.mpr hw₂_pos))
      (Nat.cast_pos.mpr (Nat.mul_pos (q₁ X).property.pos (q₂ X).property.pos))
  rw [Real.dist_eq]
  have hdiv :
      |divProb G S X ((q₁ X).val * (q₂ X).val) /
        (((localWeight G S (q₁ X) : ℝ) * (localWeight G S (q₂ X) : ℝ)) /
          (((q₁ X).val * (q₂ X).val : ℕ) : ℝ)) - 1| =
      |divProb G S X ((q₁ X).val * (q₂ X).val) -
        ((localWeight G S (q₁ X) : ℝ) * (localWeight G S (q₂ X) : ℝ)) /
          (((q₁ X).val * (q₂ X).val : ℕ) : ℝ)| /
        (((localWeight G S (q₁ X) : ℝ) * (localWeight G S (q₂ X) : ℝ)) /
          (((q₁ X).val * (q₂ X).val : ℕ) : ℝ)) := by
    calc |divProb G S X ((q₁ X).val * (q₂ X).val) /
            (((localWeight G S (q₁ X) : ℝ) * (localWeight G S (q₂ X) : ℝ)) /
              (((q₁ X).val * (q₂ X).val : ℕ) : ℝ)) - 1|
        = |(divProb G S X ((q₁ X).val * (q₂ X).val) -
              ((localWeight G S (q₁ X) : ℝ) * (localWeight G S (q₂ X) : ℝ)) /
                (((q₁ X).val * (q₂ X).val : ℕ) : ℝ)) /
            (((localWeight G S (q₁ X) : ℝ) * (localWeight G S (q₂ X) : ℝ)) /
              (((q₁ X).val * (q₂ X).val : ℕ) : ℝ))| := by
          rw [sub_div, div_self hwq_pos.ne']
      _ = |divProb G S X ((q₁ X).val * (q₂ X).val) -
            ((localWeight G S (q₁ X) : ℝ) * (localWeight G S (q₂ X) : ℝ)) /
              (((q₁ X).val * (q₂ X).val : ℕ) : ℝ)| /
            (((localWeight G S (q₁ X) : ℝ) * (localWeight G S (q₂ X) : ℝ)) /
              (((q₁ X).val * (q₂ X).val : ℕ) : ℝ)) := by
          rw [abs_div, abs_of_pos hwq_pos]
  rw [hdiv, div_lt_iff₀ hwq_pos]
  nlinarith

/-- Central range `[T, X ^ (1 / T)]` (`T = log (log X)`) uniform relative asymptotic for one prime,
matching `abelian.tex` `#L201-L204`. -/
theorem divProb_prime_central_range (S : PrimeSet) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let T := Real.log (Real.log X)
      ∀ q : Nat.Primes, T ≤ (q.val : ℝ) → (q.val : ℝ) ≤ X ^ (1 / T) →
        |divProb G S X q.val - (localWeight G S q : ℝ) / (q.val : ℝ)| ≤
          ε * ((localWeight G S q : ℝ) / (q.val : ℝ)) := by
  obtain ⟨M, δ, X₀, hδ_pos, hX₀_e, huni⟩ := divProb_prime_uniform_asymptotic G S hε
  have hT_top : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop X₀,
    hT_top.eventually (eventually_ge_atTop (max (M : ℝ) (1 / δ))),
    hT_top.eventually (eventually_gt_atTop (0 : ℝ))] with X hXX₀ hT_ge hT_pos
  intro T q hq_lo hq_hi
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_e.trans hXX₀)
  have hlogX_pos : 0 < Real.log X :=
    Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) (hX₀_e.trans hXX₀))
  have hqM : M ≤ q.val := by
    have h : (M : ℝ) ≤ (q.val : ℝ) := (le_max_left _ _).trans (hT_ge.trans hq_lo)
    exact_mod_cast h
  have hlogq : Real.log (q.val : ℝ) ≤ δ * Real.log X := by
    have hq_pos : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast q.property.pos
    have h1 : Real.log (q.val : ℝ) ≤ Real.log (X ^ (1 / T)) := Real.log_le_log hq_pos hq_hi
    rw [Real.log_rpow hX_pos] at h1
    have h2 : 1 / T ≤ δ := by
      have hT_inv : 1 / δ ≤ T := (le_max_right _ _).trans hT_ge
      rw [div_le_iff₀ hT_pos]
      have h := (div_le_iff₀ hδ_pos).mp hT_inv
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hlogX_pos.le)
  exact huni X hXX₀ q hqM hlogq

/-- Central range `[T, X ^ (1 / T)]` (`T = log (log X)`) uniform relative asymptotic for two
distinct primes, matching `abelian.tex` `#L201-L204`. -/
theorem divProb_two_primes_central_range (S : PrimeSet) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let T := Real.log (Real.log X)
      ∀ q₁ q₂ : Nat.Primes, q₁ ≠ q₂ →
        T ≤ (q₁.val : ℝ) → (q₁.val : ℝ) ≤ X ^ (1 / T) →
        T ≤ (q₂.val : ℝ) → (q₂.val : ℝ) ≤ X ^ (1 / T) →
        |divProb G S X (q₁.val * q₂.val) -
          ((localWeight G S q₁ : ℝ) * (localWeight G S q₂ : ℝ)) /
            ((q₁.val * q₂.val : ℕ) : ℝ)| ≤
          ε * (((localWeight G S q₁ : ℝ) * (localWeight G S q₂ : ℝ)) /
            ((q₁.val * q₂.val : ℕ) : ℝ)) := by
  obtain ⟨M, δ, X₀, hδ_pos, hX₀_e, huni⟩ := divProb_two_primes_uniform_asymptotic G S hε
  have hT_top : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop X₀,
    hT_top.eventually (eventually_ge_atTop (max (M : ℝ) (2 / δ))),
    hT_top.eventually (eventually_gt_atTop (0 : ℝ))] with X hXX₀ hT_ge hT_pos
  intro T q₁ q₂ hne hq₁_lo hq₁_hi hq₂_lo hq₂_hi
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) (hX₀_e.trans hXX₀)
  have hlogX_pos : 0 < Real.log X :=
    Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) (hX₀_e.trans hXX₀))
  have hq₁M : M ≤ q₁.val := by
    have h : (M : ℝ) ≤ (q₁.val : ℝ) := (le_max_left _ _).trans (hT_ge.trans hq₁_lo)
    exact_mod_cast h
  have hq₂M : M ≤ q₂.val := by
    have h : (M : ℝ) ≤ (q₂.val : ℝ) := (le_max_left _ _).trans (hT_ge.trans hq₂_lo)
    exact_mod_cast h
  have hlog : Real.log ((q₁.val * q₂.val : ℕ) : ℝ) ≤ δ * Real.log X := by
    have hq₁_pos : (0 : ℝ) < (q₁.val : ℝ) := by exact_mod_cast q₁.property.pos
    have hq₂_pos : (0 : ℝ) < (q₂.val : ℝ) := by exact_mod_cast q₂.property.pos
    have h1 : Real.log (q₁.val : ℝ) ≤ (1 / T) * Real.log X := by
      simpa [Real.log_rpow hX_pos] using Real.log_le_log hq₁_pos hq₁_hi
    have h2 : Real.log (q₂.val : ℝ) ≤ (1 / T) * Real.log X := by
      simpa [Real.log_rpow hX_pos] using Real.log_le_log hq₂_pos hq₂_hi
    have hsum : Real.log ((q₁.val * q₂.val : ℕ) : ℝ) ≤ (2 / T) * Real.log X := by
      rw [Nat.cast_mul, Real.log_mul hq₁_pos.ne' hq₂_pos.ne']
      linarith [show (1 / T) * Real.log X + (1 / T) * Real.log X = (2 / T) * Real.log X by ring]
    have h2T : 2 / T ≤ δ := by
      have hT_inv : 2 / δ ≤ T := (le_max_right _ _).trans hT_ge
      rw [div_le_iff₀ hT_pos]
      have h := (div_le_iff₀ hδ_pos).mp hT_inv
      linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right h2T hlogX_pos.le)
  exact huni X hXX₀ q₁ q₂ hne hq₁M hq₂M hlog

end RelativeAsymptotic

end ECPoints.Conductor

#print axioms ECPoints.Conductor.D_div_sum_eq_mul_D_coprime_sum
#print axioms ECPoints.Conductor.divProb_le_const_mul
#print axioms ECPoints.Conductor.divProb_prime_le_const_mul
#print axioms ECPoints.Conductor.divProb_two_primes_le_const_mul
#print axioms ECPoints.Conductor.divProb_uniform_asymptotic_general
#print axioms ECPoints.Conductor.divProb_prime_uniform_asymptotic
#print axioms ECPoints.Conductor.divProb_two_primes_uniform_asymptotic
#print axioms ECPoints.Conductor.divProb_prime_tendsto_rel
#print axioms ECPoints.Conductor.divProb_two_primes_tendsto_rel
#print axioms ECPoints.Conductor.divProb_prime_central_range
#print axioms ECPoints.Conductor.divProb_two_primes_central_range
