import Bridge.PowerLocalExtreme
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Endpoints of the selected prime intervals after a fixed rescaling

For the real cutoff cY, the lower endpoint differs from that for Y by at
most a fixed factor. The number of prime divisors in this closed band has
bounded expectation. At the upper end, removing one geometric interval
still leaves the upper central cutoff for Y below the selected endpoint.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
namespace ECPoints.PowerLocal.Selected
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open Filter Topology
open scoped Classical

def lower (X : ℝ) : ℝ := Real.exp ((Real.log X) ^ (1 / 20 : ℝ))

def count (c Y : ℝ) (m : ℕ) : ℝ :=
  (m.primeFactors.filter fun p : ℕ => lower Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ lower (c * Y)).card

private theorem lower_mul {c Y : ℝ} (hc : 1 ≤ c) (hY : 1 ≤ Y) :
    lower (c * Y) ≤ lower c * lower Y := by
  unfold lower
  rw [Real.log_mul (zero_lt_one.trans_le hc).ne' (zero_lt_one.trans_le hY).ne',
    ← Real.exp_add, Real.exp_le_exp]
  exact Real.rpow_add_le_add_rpow (Real.log_nonneg hc) (Real.log_nonneg hY)
    (by norm_num) (by norm_num)

private def band (c Y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊lower (c * Y)⌋₊).filter fun p : ℕ =>
    lower Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ lower (c * Y)

private theorem count_eq (c Y : ℝ) (m : ℕ) :
    count c Y m = ((m.primeFactors ∩ band c Y).card : ℝ) := by
  unfold count
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext p
  simp only [band, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
  exact ⟨fun h => ⟨h.1, ⟨(Nat.prime_of_mem_primeFactors h.1).pos, Nat.le_floor h.2.2⟩, h.2⟩,
    fun h => ⟨h.1, h.2.2⟩⟩

/-- Enlarge the interval slightly on the left so the reciprocal-prime
estimate for an open left endpoint also counts equality at the cutoff. -/
private theorem harmonic {c Y : ℝ} (hc : 1 ≤ c) (hY : 1 ≤ Y) :
    ∑ p ∈ (band c Y).filter Nat.Prime, (1 : ℝ) / p ≤ 2 * lower c + 2 := by
  have ha : 1 ≤ lower Y := Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hY) _)
  have hp : 0 < lower Y / 2 := by linarith
  have hρ : 0 ≤ 2 * lower c := mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hb : lower (c * Y) ≤ (1 + 2 * lower c) * (lower Y / 2) := by
    exact (lower_mul hc hY).trans (by linarith only [hp])
  have hsub : (band c Y).filter Nat.Prime ⊆
      (Finset.Icc 1 ⌊lower (c * Y)⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ lower Y / 2 < (p : ℝ) ∧ (p : ℝ) ≤ lower (c * Y)) := by
    intro p h
    obtain ⟨hmem, hprime⟩ := Finset.mem_filter.mp h
    obtain ⟨hr, hl, hu⟩ := Finset.mem_filter.mp hmem
    exact Finset.mem_filter.mpr ⟨hr, hprime, lt_of_lt_of_le (by linarith only [hp]) hl, hu⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  refine (sum_prime_inv_short_interval_le hp hρ hb).trans (add_le_add_right ?_ _)
  exact (div_le_iff₀ hp).mpr (by linarith only [ha])

variable (G : Type*) [Group G] [Fintype G] [Nontrivial G] (S : PrimeSet)

theorem bounded_expectation {c : ℝ} (hc : 1 ≤ c) :
    ∃ K : ℝ, ∀ᶠ Y : ℝ in atTop, weightedExp G S Y (count c Y) ≤ K := by
  obtain ⟨C, hC, hdiv⟩ := divProb_prime_le_const_mul G S
  refine ⟨C * Fintype.card G * (2 * lower c + 2), ?_⟩
  filter_upwards [hdiv, eventually_ge_atTop (1 : ℝ)] with Y hd hY
  rw [show count c Y = _ from funext (count_eq c Y), weightedExp_sum_prime_indicator]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic hc hY)
    (show 0 ≤ C * (Fintype.card G : ℝ) by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p h => ?_
  let q : Nat.Primes := ⟨p, (Finset.mem_filter.mp h).2⟩
  have hw : (localWeight G S q : ℝ) ≤ Fintype.card G :=
    Nat.cast_le.mpr ((localWeight_le_card_sub_one G S q).trans (Nat.sub_le _ _))
  exact (hd q).trans ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hw (Nat.cast_nonneg p : (0 : ℝ) ≤ p)) hC.le).trans_eq
      (by ring))

theorem tendsto_event {c δ : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) :
    Tendsto (fun Y => eventProb G S Y (fun m => δ * scale Y ≤ count c Y m))
      atTop (𝓝 0) := by
  obtain ⟨K, hk⟩ := bounded_expectation G S hc
  have ht := scale_top.const_mul_atTop hδ
  have hlim : Tendsto (fun Y => K / (δ * scale Y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine squeeze_zero' (Eventually.of_forall fun Y => eventProb_nonneg G S Y _) ?_ hlim
  filter_upwards [hk, ht.eventually_gt_atTop 0] with Y hy hp
  exact (eventProb_markov G S Y (f := count c Y) (fun _ => Nat.cast_nonneg _) hp).trans
    (div_le_div_of_nonneg_right hy hp.le)

/-- The lower edge of the final possibly incomplete geometric interval
eventually exceeds the upper central cutoff for Y. -/
theorem upper {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ Y : ℝ in atTop,
      Y ^ (1 / scale Y) ≤ (c * Y) ^ (1 / 4 : ℝ) / (1 + (Real.log (c * Y))⁻¹ ^ 2) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    scale_top.eventually_ge_atTop 8,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).eventually_ge_atTop 2]
    with Y hy hl ht hr
  have hy0 := zero_lt_one.trans_le hy
  have hcy : Y ≤ c * Y := le_mul_of_one_le_left hy0.le hc
  have hlc := hl.trans (Real.log_le_log hy0 hcy)
  have hi : 0 ≤ (Real.log (c * Y))⁻¹ := inv_nonneg.mpr (zero_le_one.trans hlc)
  have hd : 1 + (Real.log (c * Y))⁻¹ ^ 2 ≤ 2 := by
    have hh := pow_le_pow_left₀ hi (inv_le_one_of_one_le₀ hlc) 2
    linarith only [hh]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (Real.log (c * Y))⁻¹ ^ 2)]
  calc
    _ ≤ Y ^ (1 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hy (one_div_le_one_div_of_le (by norm_num) ht))
        (hd.trans hr) (by positivity) (by positivity)
    _ = Y ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hy0]; norm_num
    _ ≤ _ := Real.rpow_le_rpow hy0.le hcy (by norm_num)

end ECPoints.PowerLocal.Selected
