import Bridge.ConductorWeights
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Conductor sieve instance and proper-subgroup negligibility

Connects the exact multiplicative conductor weights in `Bridge.ConductorWeights`
to `ECPoints.Conductor.Sieve` (`Bridge.Sieve`):
- `regular_variation_of_log_power`: any function asymptotic to `c * x * (log x)^k`
  (`c > 0`) is eventually positive and satisfies `D(x/q) / D(x) → 1/q`.
- `conductorSieve`: proves `ECPoints.Conductor.Sieve (Monoid.exponent G) S_big (D_sum G S) (A_sum G S a)`
  for every nonidentity element `g : G` (with `a = φ(orderOf g)`).
- `proper_subgroup_negligible`: for every proper subgroup `H < G`,
  `D_sum H S x / D_sum G S x → 0` (`abelian.tex` #L149-L152).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology
open scoped Classical

/-! ## 1. Regular variation from `c * x * (log x)^k` asymptotics -/

/-- A function `D : ℝ → ℝ` has conductor-type asymptotic `D(x) ~ c * x * (log x)^k`. -/
def HasLogPowerAsymptotic (D : ℝ → ℝ) (k : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ Tendsto (fun x : ℝ => D x / (x * (Real.log x) ^ k)) atTop (𝓝 c)

lemma eventually_pos_x_log_pow (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, 0 < x * (Real.log x) ^ k := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  positivity

lemma eventually_pos_of_log_power {D : ℝ → ℝ} {k : ℕ} {c : ℝ}
    (hD : HasLogPowerAsymptotic D k c) :
    ∀ᶠ x : ℝ in atTop, 0 < D x := by
  filter_upwards [eventually_pos_x_log_pow k, hD.2.eventually (Ioi_mem_nhds hD.1)] with x hx hd
  have := mul_pos hd hx
  rwa [div_mul_cancel₀ _ hx.ne'] at this

lemma tendsto_log_div_ratio {q : ℝ} (hq : 0 < q) :
    Tendsto (fun x : ℝ => Real.log (x / q) / Real.log x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - Real.log q / Real.log x) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.log_div hx0 hq.ne', sub_div, div_self hlog0]

/-- Any function asymptotic to `c * x * (log x)^k` (`c > 0`) satisfies
`D(x / q) / D(x) → 1 / q` for every `q > 0`. -/
theorem regular_variation_of_log_power {D : ℝ → ℝ} {k : ℕ} {c : ℝ}
    (hD : HasLogPowerAsymptotic D k c) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun x : ℝ => D (x / q) / D x) atTop (𝓝 (1 / q)) := by
  have hdiv : Tendsto (fun x : ℝ => x / q) atTop atTop :=
    tendsto_id.atTop_div_const hq
  have hnum : Tendsto (fun x : ℝ => D (x / q) / ((x / q) * (Real.log (x / q)) ^ k))
      atTop (𝓝 c) := hD.2.comp hdiv
  have hratio_c : Tendsto
      (fun x : ℝ =>
        (D (x / q) / ((x / q) * (Real.log (x / q)) ^ k)) /
        (D x / (x * (Real.log x) ^ k)))
      atTop (𝓝 (c / c)) := hnum.div hD.2 hD.1.ne'
  rw [div_self hD.1.ne'] at hratio_c
  have hlogk : Tendsto (fun x : ℝ => (Real.log (x / q) / Real.log x) ^ k) atTop (𝓝 1) := by
    simpa only [one_pow] using (tendsto_log_div_ratio hq).pow k
  have hprod : Tendsto
      (fun x : ℝ =>
        ((D (x / q) / ((x / q) * (Real.log (x / q)) ^ k)) /
         (D x / (x * (Real.log x) ^ k))) *
        ((1 / q) * (Real.log (x / q) / Real.log x) ^ k))
      atTop (𝓝 (1 * ((1 / q) * 1))) :=
    hratio_c.mul (tendsto_const_nhds.mul hlogk)
  simp only [one_mul, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 q), eventually_pos_of_log_power hD,
    hdiv.eventually (eventually_gt_atTop (1 : ℝ))] with x hx hDx hxq
  have hx1 : 1 < x := (le_max_left 1 q).trans_lt hx
  have hx0 : x ≠ 0 := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  have hlogxq : Real.log (x / q) ≠ 0 := (Real.log_pos hxq).ne'
  have hDx0 : D x ≠ 0 := hDx.ne'
  have hq0 : q ≠ 0 := hq.ne'
  rw [div_pow]
  field_simp

/-- Lower logarithmic exponent is strictly negligible: if `k₁ < k₂` then
`D₁(x) / D₂(x) → 0`. -/
theorem ratio_tendsto_zero_of_lt_log_power {D₁ D₂ : ℝ → ℝ} {k₁ k₂ : ℕ} {c₁ c₂ : ℝ}
    (h1 : Tendsto (fun x : ℝ => D₁ x / (x * (Real.log x) ^ k₁)) atTop (𝓝 c₁))
    (h2 : HasLogPowerAsymptotic D₂ k₂ c₂) (hlt : k₁ < k₂) :
    Tendsto (fun x : ℝ => D₁ x / D₂ x) atTop (𝓝 0) := by
  have hratio : Tendsto
      (fun x : ℝ =>
        (D₁ x / (x * (Real.log x) ^ k₁)) / (D₂ x / (x * (Real.log x) ^ k₂)))
      atTop (𝓝 (c₁ / c₂)) := h1.div h2.2 h2.1.ne'
  have hd : 1 ≤ k₂ - k₁ := by omega
  have hpow : Tendsto (fun x : ℝ => (Real.log x) ^ (k₂ - k₁)) atTop atTop :=
    (tendsto_pow_atTop (by omega : k₂ - k₁ ≠ 0)).comp Real.tendsto_log_atTop
  have hinv : Tendsto (fun x : ℝ => ((Real.log x) ^ (k₂ - k₁))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hmul : Tendsto
      (fun x : ℝ =>
        ((D₁ x / (x * (Real.log x) ^ k₁)) / (D₂ x / (x * (Real.log x) ^ k₂))) *
          ((Real.log x) ^ (k₂ - k₁))⁻¹)
      atTop (𝓝 ((c₁ / c₂) * 0)) := hratio.mul hinv
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_pos_of_log_power h2] with x hx hD2
  have hx0 : x ≠ 0 := by linarith
  have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hpow_eq : (Real.log x) ^ k₂ = (Real.log x) ^ k₁ * (Real.log x) ^ (k₂ - k₁) := by
    rw [← pow_add, Nat.add_sub_of_le hlt.le]
  rw [hpow_eq]
  field_simp

/-! ## 2. Exact `ECPoints.Conductor.Sieve` instance for `w_G(m)` -/

/-- The finite set of all primes `q ≤ N`. -/
def smallPrimes (N : ℕ) : PrimeSet :=
  (Finset.range (N + 1)).subtype Nat.Prime

theorem mem_smallPrimes {N : ℕ} {q : Nat.Primes} :
    q ∈ smallPrimes N ↔ q.val ≤ N :=
  (Finset.mem_subtype (p := Nat.Prime) (s := Finset.range (N + 1)) (a := q)).trans
    (Finset.mem_range.trans Nat.lt_succ_iff)

section ConductorSieve

variable (G : Type*) [Group G] [Fintype G]

/-- Excluded prime set `S ∪ {q ≤ 4|G|}` ensuring `w_G(q) / q < 1/4` for all `q ∉ S_big`. -/
def sieveExclude (S : PrimeSet) : PrimeSet :=
  S ∪ smallPrimes (4 * Fintype.card G)

/-- Main sieve theorem: given the conductor asymptotic `D_sum G S x ~ c * x * (log x)^(τ(G) - 1)`
(`c > 0`), for every nonidentity `g : G`, the multiplicative conductor weight satisfies
`ECPoints.Conductor.Sieve (Monoid.exponent G) (sieveExclude G S) (D_sum G S) (A_sum G S (φ(orderOf g)))`. -/
theorem conductorSieve (S : PrimeSet) {c : ℝ}
    (hD : HasLogPowerAsymptotic (D_sum G S) (tau G - 1) c)
    {g : G} (hg : g ≠ 1) :
    Sieve (Monoid.exponent G) (sieveExclude G S)
      (D_sum G S) (A_sum G S (Nat.totient (orderOf g) : ℝ)) := by
  let a : ℝ := (Nat.totient (orderOf g) : ℝ)
  obtain ⟨ha1_nat, hale_nat⟩ := totient_orderOf_bounds G hg
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha1_nat
  have hale : a ≤ ((Fintype.card G - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hale_nat
  refine ⟨eventually_pos_of_log_power hD, Eventually.of_forall (A_sum_empty G S a), ?_, ?_⟩
  · intro q _ _
    have hqpos : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
    exact regular_variation_of_log_power hD hqpos
  · intro T hT q hqSbig hqmod hqT
    have hqS : q ∉ S := fun h => hqSbig (Finset.mem_union_left _ h)
    have hqsmall : q ∉ smallPrimes (4 * Fintype.card G) :=
      fun h => hqSbig (Finset.mem_union_right _ h)
    have hqgt : 4 * Fintype.card G < q.val := by
      have := mt mem_smallPrimes.mpr hqsmall
      omega
    have hwq : localWeight G S q = Fintype.card G - 1 :=
      localWeight_eq_card_sub_one G S hqS hqmod
    have hqpos : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
    refine ⟨Z_sum G S a T q, (localWeight G S q : ℝ), a, ha1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hwq]
      exact hale
    · rw [hwq, div_lt_iff₀ hqpos]
      have hcard_pos : 1 ≤ Fintype.card G := Fintype.card_pos
      have h1 : ((Fintype.card G - 1 : ℕ) : ℝ) < (Fintype.card G : ℝ) := by
        rw [Nat.cast_sub hcard_pos, Nat.cast_one]
        linarith
      have h2 : (4 * Fintype.card G : ℝ) < (q.val : ℝ) := by exact_mod_cast hqgt
      linarith
    · have hnonneg : ∀ r : Nat.Primes, 0 ≤ sievePrimeWeight G S a T r := by
        intro r
        unfold sievePrimeWeight
        split_ifs with hrT
        · obtain ⟨hrSbig, hrmod⟩ := hT r hrT
          have hrS : r ∉ S := fun h => hrSbig (Finset.mem_union_left _ h)
          rw [localWeight_eq_card_sub_one G S hrS hrmod]
          linarith
        · positivity
      exact Eventually.of_forall fun x => Z_sum_nonneg_le G S a T q x hnonneg
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact A_sum_split G S a T hqT hx
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact A_sum_insert G S a T hqT hx

/-- Proper-subgroup negligibility (`abelian.tex` #L149-L152): if `H < G` is a proper
subgroup, then `D_sum H S x / D_sum G S x → 0` under their respective conductor asymptotics. -/
theorem proper_subgroup_negligible (S : PrimeSet) {H : Subgroup G} (hH : H < ⊤)
    {cH cG : ℝ}
    (hDH : Tendsto (fun x : ℝ => D_sum H S x / (x * (Real.log x) ^ (tau H - 1))) atTop (𝓝 cH))
    (hDG : HasLogPowerAsymptotic (D_sum G S) (tau G - 1) cG)
    [Nontrivial H] :
    Tendsto (fun x : ℝ => D_sum H S x / D_sum G S x) atTop (𝓝 0) := by
  have hlt : tau H - 1 < tau G - 1 := by
    have h1 := tau_pos H
    have h2 := tau_strict_lt_of_lt G hH
    omega
  exact ratio_tendsto_zero_of_lt_log_power hDH hDG hlt

end ConductorSieve

end ECPoints.Conductor

#print axioms ECPoints.Conductor.regular_variation_of_log_power
#print axioms ECPoints.Conductor.conductorSieve
#print axioms ECPoints.Conductor.proper_subgroup_negligible
