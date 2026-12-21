import Bridge.HaarFiniteSampleCuts
import Bridge.ConductorBadFields
import Bridge.PowerLocalIntervals

/-!
# Discarding events at the original cutoff

After fixing exceptional factors the remaining conductor is sampled
up to Y while the geometric intervals still use X = c Y.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Function Filter
open scoped Classical Topology


variable (G : Type) [CommGroup G] [Fintype G] [Nontrivial G] (S : PrimeSet)

theorem fixed_event {c : ℝ} (hc : 1 ≤ c) (P : ℝ → ℕ → Prop)
    (h : Tendsto (fun X => eventProb G S X (P X)) atTop (𝓝 0)) :
    Tendsto (fun Y => eventProb G S Y (P (c * Y))) atTop (𝓝 0) := by
  obtain ⟨δ, X₀, hδ, _, hD⟩ :=
    D_sum_div_ratio_uniform G S (ε := 1 / 2) (by norm_num)
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have tc : Tendsto (fun Y : ℝ => c * Y) atTop atTop :=
    tendsto_id.const_mul_atTop hc'
  have td := (Real.tendsto_log_atTop.comp tc).const_mul_atTop hδ
  have hi : 0 < (1 / 2 : ℝ) / c := by positivity
  have ht := (h.comp tc).div_const ((1 / 2 : ℝ) / c)
  rw [zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ => eventProb_nonneg _ _ _ _)) ?_ ht
  filter_upwards [eventually_ge_atTop (0 : ℝ), tc.eventually_ge_atTop X₀,
    td.eventually_ge_atTop (Real.log c)] with Y hY hX hr
  have hlow := (abs_le.mp (hD (c * Y) hX c hc hr)).1
  rw [mul_div_cancel_left₀ _ hc'.ne'] at hlow
  have hrat : (1 / 2 : ℝ) / c ≤ D_sum G S Y / D_sum G S (c * Y) := by
    have he : 1 / c = (1 / 2 : ℝ) / c + (1 / 2 : ℝ) / c := by ring
    linarith
  have hne : D_sum G S Y ≠ 0 := by
    intro e
    rw [e,zero_div] at hrat
    exact hi.not_ge hrat
  have hYX : Y ≤ c * Y := le_mul_of_one_le_left hY hc
  change eventProb G S Y (P (c * Y)) ≤ eventProb G S (c * Y) (P (c * Y)) / _
  rw [le_div_iff₀ hi]
  refine (mul_le_mul_of_nonneg_left hrat (eventProb_nonneg G S Y (P (c * Y)))).trans ?_
  unfold eventProb
  rw [div_mul_div_cancel₀ hne]
  refine div_le_div_of_nonneg_right ?_ (D_sum_nonneg G S _)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => conductorWeight_nonneg G S m)
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
  exact ⟨⟨hm.1.1, hm.1.2.trans (Nat.floor_mono hYX)⟩, hm.2⟩

theorem fixed_omega {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun Y => prob (fun x : Sample G S Y =>
      (Real.log (Real.log (c * Y))) ^ 2 < (x.1.val.primeFactors.card : ℝ))) atTop (𝓝 0) := by
    let P := fun (X : ℝ) (m : ℕ) => (Real.log (Real.log X)) ^ 2 < (m.primeFactors.card : ℝ)
    exact sample_cut G S (fun Y => P (c * Y)) (fixed_event G S hc P
      (eventProb_omega_gt_T_sq_tendsto_zero G S))

theorem fixed_collision {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun Y => prob (fun x : Sample G S Y =>
      hasIntervalCollision (Intervals.indices (c * Y)) (Intervals.a (c * Y))
        (Intervals.b (c * Y)) x.1.val)) atTop (𝓝 0) := by
  let P := fun X => hasIntervalCollision (Intervals.indices X) (Intervals.a X) (Intervals.b X)
  exact sample_cut G S (fun Y => P (c * Y)) (fixed_event G S hc P
    (geomInterval_collision_tendsto_zero G S (η := 1 / 20) (by norm_num) (by norm_num)))

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.fixed_event
#print axioms ECPoints.Conductor.HaarFinite.Tame.fixed_omega
#print axioms ECPoints.Conductor.HaarFinite.Tame.fixed_collision
