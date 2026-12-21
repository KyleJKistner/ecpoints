import Bridge.HaarFiniteBudget
import Bridge.HaarFiniteOuterSample
import Bridge.PowerLocalBoxIntervalsSample

/-!
# Boxes for almost all marked characters at the paper's cutoff

The exceptional primes and the wild conductor change the remaining
budget Y. The positions, collision test and interval ratio are all
determined at the outer cutoff X.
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


variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}

structure BoxReady (X : ℝ) (x : Sample G S Y) : Prop where
  large : 1 < X
  simple : Box.noCollision X x
  few : (x.1.val.primeFactors.card : ℝ) ≤ scale X ^ 2
  budget : (x.1.val : ℝ) * (1 + (Real.log X)⁻¹ ^ 2) ^ x.1.val.primeFactors.card ≤ Y

theorem sample_box_ready (G : Type) [CommGroup G] [Fintype G] [Nontrivial G]
    (S : PrimeSet) {c : ℝ} (hc : 1 ≤ c) :
    rare (fun Y (x : Sample G S Y) => ¬BoxReady (c * Y) x) := by
  have ho : rare (fun Y (x : Sample G S Y) =>
      scale (c * Y) ^ 2 < (x.1.val.primeFactors.card : ℝ)) := fixed_omega G S hc
  have he : rare (fun Y (x : Sample G S Y) =>
      Y / (1 + (Real.log Y)⁻¹ ^ 2) ^ (4 * scale Y ^ 2) < (x.1.val : ℝ)) :=
    sample_cut G S (fun Y m =>
      Y / (1 + (Real.log Y)⁻¹ ^ 2) ^ (4 * scale Y ^ 2) < (m : ℝ))
      (eventProb_endpoint_shift_tendsto_zero G S (c := 4) (by norm_num))
  have hc' : rare (fun Y (x : Sample G S Y) =>
      hasIntervalCollision (Intervals.indices (c * Y)) (Intervals.a (c * Y))
        (Intervals.b (c * Y)) x.1.val) := fixed_collision G S hc
  apply (hc'.union (ho.union he)).weaken
  filter_upwards [eventually_gt_atTop (1 : ℝ), scale_pair hc] with Y hY ht
  intro x h
  by_contra! H
  have hYX : Y ≤ c * Y := le_mul_of_one_le_left (zero_lt_one.trans hY).le hc
  exact h ⟨hY.trans_le hYX, H.1, H.2.1, endpoint_budget hY hYX ht H.2.1 H.2.2⟩

variable [Nontrivial G] (p : Nat.Primes) (T : PrimeSet)
  (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

theorem marked_box_ready :
    rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬BoxReady X (reduced T (markedCoordinates p hp hG φ))) :=
  marked_outer_negligible p T hp hG (fun X _ x => ¬BoxReady X x)
    (fun _ hc => sample_box_ready G _ hc)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.sample_box_ready
#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_box_ready
