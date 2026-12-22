import Bridge.ProcyclicTiltBandsCount
import Bridge.ProcyclicTiltBandsSites

/-!
# Frequency of the complete archived pool and a growing number of spare sites
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Exclusion.Pair.Sites
open Filter Finset
open scoped Topology Classical



open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 180000

variable {G : Type} [CommGroup G] [Fintype G]
  {T : PrimeSet} {X : ℝ} {p : Nat.Primes} {k n : ℕ}

open ECPoints.Curve
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1))))
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G) (order : Nat.card C = p.val^(n+1))
    (hi : (residual E p).IsIrreducible)

/-- There is room for m active positions plus a separate auxiliary one.
We allow every recording mask, including masks chosen later. -/
def room (C : Subgroup G) (m : ℕ) (X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  BoxReady X (reduced T (markedCoordinates p hp hG φ)) ∧
    ∀ move : ℕ → Prop, m+1 ≤ (bands C (record E p k ℓ move T hp hG φ)).card

variable [Nontrivial G]

include hC order in
theorem frequency {δ : ℝ} (hd : 0 < δ) :
    rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬(BoxReady X (reduced T (markedCoordinates p hp hG φ)) ∧
        ∀ move : ℕ → Prop, |((bands C (record E p k ℓ move T hp hG φ)).card : ℝ) /
          scale X - 19 * rate E p n 0 / 20| < δ)) := by
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    have : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  have h : rare (fun X (φ : ↥(MarkedSpace G X)) =>
      δ ≤ |chosenNumber E p T C 0 X φ.val / scale X - 19 * rate E p n 0 / 20|) :=
    chosen_count E p T hp hG hC order 0 hd
  apply ((marked_box_ready p T hp hG).union h).subset
  intro X φ bad
  by_cases b : BoxReady X (reduced T (markedCoordinates p hp hG φ))
  · right
    by_contra! small
    apply bad
    refine ⟨b,fun move => ?_⟩
    rw [bands_card E p k ℓ move T hp hG φ C b hC]
    exact small
  exact Or.inl b

include hC order hi in
theorem many (m : ℝ → ℕ)
    (hm : Tendsto (fun X => (m X : ℝ) / scale X) atTop (𝓝 0)) :
    rare (fun X (φ : ↥(MarkedSpace G X)) => ¬room E p k ℓ T hp hG C (m X) X φ) := by
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    have : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  let r := 19 * rate E p n 0 / 20
  have hr : 0 < r := div_pos (mul_pos (by norm_num) (rate_zero_pos E p hp hi n)) (by norm_num)
  apply (frequency E p k ℓ T hp hG hC order (half_pos hr)).weaken
  filter_upwards [scale_top.eventually_gt_atTop 0, hm.eventually (gt_mem_nhds (half_pos hr))]
    with X hx h
  intro φ bad enough
  apply bad
  refine ⟨enough.1,fun move => ?_⟩
  have he := (abs_lt.mp (enough.2 move)).1
  have le : (m X : ℝ) / scale X <
      ((bands C (record E p k ℓ move T hp hG φ)).card : ℝ) / scale X := by
    change (m X : ℝ) / scale X < r/2 at h
    unfold r at h he
    linarith
  exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hx).mp le)

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.room
#print axioms ECPoints.Exclusion.Pair.Sites.frequency
#print axioms ECPoints.Exclusion.Pair.Sites.many
