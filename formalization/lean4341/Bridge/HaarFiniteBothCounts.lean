import Bridge.HaarFiniteIntervalWidths
import Bridge.PowerLocalIntervals
import Bridge.CurveImage

/-!
# The two counts in the marked abelian family

For each prescribed nontrivial cyclic inertia subgroup and width, both
frequencies converge jointly at the original normalization. The selected
primes range over the complete geometric intervals of ratio 1 + (log X)⁻².
The rate uses the residual image. For full and coprime images, the
values are given by rates_full and rates_coprime respectively.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top

variable {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G)
    {n : ℕ} (order : Nat.card C = p.val^(n+1))

open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef

def fullNumber (C : Subgroup G) (d : ℕ) (φ : MarkedExt G) : ℝ :=
  inertiaCount ({p} ∪ T) C (fun q => MarkedData.width E p q = d) φ

def chosenNumber (C : Subgroup G) (d : ℕ) (X : ℝ) (φ : MarkedExt G) : ℝ :=
  inertiaCount ({p} ∪ T) C
    (fun q => Intervals.selected X q ∧ MarkedData.width E p q = d) φ

include hp hG hC order in
theorem chosen_count (d : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun X => prob (fun φ : ↥(MarkedSpace G X) =>
      δ ≤ |chosenNumber E p T C d X φ.val / scale X - 19 * rate E p n d / 20|))
      atTop (𝓝 0) :=
  marked_selected_count E p T hp hG hC order d Intervals.selected Intervals.selected_bounds hd

include hp hG hC order in
theorem marked_both_counts (d : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun X => prob (fun φ : ↥(MarkedSpace G X) =>
      δ ≤ |fullNumber E p T C d φ.val / scale X - rate E p n d| ∨
      δ ≤ |chosenNumber E p T C d X φ.val / scale X - 19 * rate E p n d / 20|))
      atTop (𝓝 0) := by
  have h := (marked_full_count E p T hp hG hC order d hd).add
    (chosen_count E p T hp hG hC order d hd)
  rw [zero_add] at h
  refine squeeze_zero (fun _ => prob_nonneg _) (fun X => ?_) h
  let : Finite (Characters G X) := finite_characters p hp hG X
  let : Finite ↥(MarkedSpace G X) := Finite.of_injective _ (markedEquiv p hp hG X).injective
  let := Fintype.ofFinite ↥(MarkedSpace G X)
  exact prob_cover (fun _ hx => hx)

include hp in
theorem rate_zero_pos (hi : (residual E p).IsIrreducible) (a : ℕ) :
    0 < rate E p a 0 := by
  rcases residual_dichotomy E p hp hi with hf | ⟨hc,_⟩
  · exact (rates_full E p a hp hf).2.2.2
  · exact (rates_coprime E p a hp hi hc).2.2.2

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.chosen_count
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.marked_both_counts
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.rate_zero_pos
