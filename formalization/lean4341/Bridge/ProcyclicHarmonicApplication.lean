import Bridge.ProcyclicHarmonicBand
import Bridge.ProcyclicHarmonicConstants
import Bridge.HaarFiniteCentralCount
import Bridge.PowerLocalCyclicLabels

/-!
# Deterministic width means and the actual central conductor counts

The comparison of label frequencies is imported only in this file.
The total contribution of a cyclic subgroup of inertia cancels the
cyclotomic degree, with every finite excluded set allowed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top

variable {G : Type} [CommGroup G] [Fintype G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (S : PrimeSet) {C : Subgroup G} (hC : C ∈ cyclicSubgroups G)
    {n : ℕ} (order : Nat.card C = p.val^(n+1))

def profile (C : Subgroup G) (d : ℕ) (q : Nat.Primes) :=
  (labels G S q).filter fun g => MarkedData.width E p q = d ∧ Subgroup.zpowers g = C

def profileWeight (C : Subgroup G) (d : ℕ) (q : Nat.Primes) :=
  ((profile E p S C d q).card:ℝ) * pWeight q

theorem profileWeight_nonneg (d : ℕ) (q : Nat.Primes) :
    0 ≤ profileWeight E p S C d q :=
  mul_nonneg (Nat.cast_nonneg _) (pWeight_pos q).le

theorem weight_ratio (d : ℕ) (q : Nat.Primes) :
    profileWeight E p S C d q / logPrime q = labelMass q (profile E p S C d q) := by
  have hp := logPrime_pos q
  unfold profileWeight pWeight labelMass
  field_simp


theorem centralFamily {u : ℝ → ℝ} (C : Subgroup G) (d : ℕ)
    (low : ∀ᶠ X in atTop, lower X ≤ u X) :
    CentralFamily S (band u) (fun _ => profile E p S C d) where
  window := central_band low
  allowed := Eventually.of_forall fun _ _ _ => filter_subset _ _

include hC order
theorem profile_density (d : ℕ) :
    LogDensity (profileWeight E p S C d) (rate E p n d) := by
  have hpos : (Nat.totient (Nat.card C) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr Nat.card_pos).ne'
  have h := width_density E p n d
  rw [← order] at h
  have den := h.const_mul (Nat.totient (Nat.card C))
  rw [mul_div_cancel₀ _ hpos] at den
  refine den.congr ?_
  have out : ∀ᶠ q in cofinite, q ∉ S :=
    eventually_cofinite.mpr (S.finite_toSet.subset fun _ hq => not_not.mp hq)
  filter_upwards [out] with q hq
  rw [profileWeight,profile,CyclicLabels.card_test S q hC (fun q =>
    MarkedData.width E p q = d),charge]
  simp only [hq,not_false_eq_true,true_and]
  split <;> simp

theorem expected_limit (d : ℕ) {u : ℝ → ℝ} {a : ℝ}
    (hu : Endpoint u a) (lt : a < 1) :
    Tendsto (fun X => expectedCount (band u) (fun _ => profile E p S C d) X / scale X)
      atTop (𝓝 ((1-a)*rate E p n d)) := by
  simpa only [weight_ratio,expectedCount,ApproxCounts.mass,expected] using
    band_mean hu lt (profileWeight_nonneg E p S d) (profile_density E p S hC order d)


theorem full_mean (d : ℕ) :
    Tendsto (fun X => expectedCount (band lower) (fun _ => profile E p S C d) X / scale X)
      atTop (𝓝 (rate E p n d)) := by
  simpa only [sub_zero,one_mul] using expected_limit E p S hC order d
    lower_endpoint zero_lt_one

theorem selected_mean (d : ℕ) :
    Tendsto (fun X => expectedCount (band selected) (fun _ => profile E p S C d) X / scale X)
      atTop (𝓝 (19*rate E p n d/20)) := by
  simpa only [show (1-(1:ℝ)/20)*rate E p n d=19*rate E p n d/20 by ring] using
    expected_limit E p S hC order d selected_endpoint (by norm_num)

variable [Nontrivial G]

theorem full_count (d : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun X => prob (fun x : Sample G S X =>
      δ ≤ |observedCount S (band lower) (fun _ => profile E p S C d) X x / scale X -
        rate E p n d|)) atTop (𝓝 0) :=
  (centralFamily E p S C d (Eventually.of_forall (fun _ => le_rfl))).frequency
    (full_mean E p S hC order d) hd

theorem selected_count (d : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun X => prob (fun x : Sample G S X =>
      δ ≤ |observedCount S (band selected) (fun _ => profile E p S C d) X x / scale X -
        19*rate E p n d/20|)) atTop (𝓝 0) :=
  (centralFamily E p S C d selected_after).frequency
    (selected_mean E p S hC order d) hd


omit hC order in
theorem lower_iff : ∀ᶠ X in atTop, ∀ q : Nat.Primes,
    q ∈ band lower X ↔ Central X q ∧ scale X < (q.val:ℝ) := by
  filter_upwards [scale_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with X hT hx
  intro q
  have hp : (0:ℝ) < q.val := Nat.cast_pos.mpr q.property.pos
  have eq : Real.log ((X:ℝ)^(1/scale X)) = upper X := by
    rw [Real.log_rpow hx,one_div,inv_mul_eq_div]
    rfl
  rw [mem_band,lower,← eq,logPrime,Real.log_lt_log_iff hT hp,
    Real.log_le_log_iff hp (Real.rpow_pos_of_pos hx _)]
  exact ⟨fun h => ⟨⟨h.1.le,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.centralFamily
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.profile_density
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.expected_limit
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.full_mean
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.selected_mean
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.full_count
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.selected_count
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.lower_iff
