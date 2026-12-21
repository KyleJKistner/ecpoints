import Bridge.PowerThinSum
import Bridge.HaarFiniteBoxReady

/-!
# Discarding conductors with a prime in a light interval

The weights on conductor labels need only a uniform one-prime upper
bound. We never condition a second time on a fixed value of the scale.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4800

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Function Filter
open scoped Classical Topology

namespace Thin

theorem prob_exists {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (P : ι → Ω → Prop) :
    prob (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, prob (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    apply prob_cover
    rintro x ⟨i,hi,hx⟩
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact Or.inl hx
    · exact Or.inr ⟨i,h,hx⟩

def hits (X : ℝ) (m : ℕ) : Prop :=
  ∃ i ∈ Intervals.indices X, ∃ q ∈ light X i, q.val ∣ m

variable (G : Type) [CommGroup G] [Fintype G] [Nontrivial G] (S : PrimeSet)

theorem prime_cap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ q : Nat.Primes,
      prob (fun x : Sample G S X => q.val ∣ x.1.val) ≤ C * (q.val : ℝ)⁻¹ := by
  obtain ⟨D,hD,h⟩ := divProb_prime_le_const_mul G S
  refine ⟨D * ((Fintype.card G - 1 : ℕ) : ℝ),by positivity,?_⟩
  filter_upwards [h] with X hx
  intro q
  rw [prob_dvd]
  apply (hx q).trans
  rw [mul_assoc,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (localWeight_le_card_sub_one G S q))
      (by positivity)) hD.le

theorem event :
    Tendsto (fun X => eventProb G S X (hits X)) atTop (𝓝 0) := by
  obtain ⟨C,hC,cap⟩ := prime_cap G S
  have lim : Tendsto (fun X : ℝ => C * (2 / Real.log X)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop (a := (2 : ℝ))).const_mul C
  refine squeeze_zero' (Eventually.of_forall (fun X => eventProb_nonneg G S X _)) ?_ lim
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),cap] with X hx hl hb
  rw [← prob_conductor]
  apply le_trans _ (mul_le_mul_of_nonneg_left (reciprocal hx hl) hC)
  rw [Finset.mul_sum]
  unfold hits
  refine (prob_exists (Intervals.indices X) (fun i (x : Sample G S X) =>
    ∃ q ∈ light X i, q.val ∣ x.1.val)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  exact (prob_exists (light X i) (fun q (x : Sample G S X) => q.val ∣ x.1.val)).trans
    (Finset.sum_le_sum (fun q _ => hb q))

end Thin
end ECPoints.Conductor.HaarFinite.Tame
#print axioms ECPoints.Conductor.HaarFinite.Tame.Thin.event
