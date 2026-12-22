import Bridge.PowerReplacementCommonWidth
import Bridge.PowerReplacementCommonReading

/-!
# The switch-trial IdealLaw also implies degree-uniform tightness

Only the same scalar estimates and sparse family are used in the two
residual-image branches. In particular no individual nonidentity
conjugacy-class estimate is an additional hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000

open ECPoints.Exclusion ECPoints.Drift
open ECPoints.Curve.Record (Cycle UnramClass classes)
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety ECPoints.PowerLocal.Conditioning
open ConductorBands.SilentBand
open Selmer.Support
variable
    (sur : Function.Surjective π) (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)


local notation "S₃" => (singleton p ∪ S : PrimeSet)


variable {g D : ℕ} (size : Nat.card G ≤ g) (h : bound E p g ≤ D) (W : IdealLaw D)

include hG sur hi size h W in
theorem uniform_ideal_of_le : TightAt π (family E p d hp π) := by
  have : Nontrivial G := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    refine lt_of_lt_of_le ?_ (Nat.card_le_card_of_surjective π sur)
    rw [Sampling.cyclic_card]
    exact one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero _)
  let T := (bad_finite E p).toFinset
  let S' := ({p} ∪ T : PrimeSet)
  have hb : ∀ q, MarkedData.bad E p q → q ∈ S' := fun q hq =>
    Finset.mem_union_right _ ((bad_finite E p).mem_toFinset.mpr hq)
  have ceiling : Split.commonDegree E p g ≤ D := (le_max_left _ _).trans h
  let F := W.family S' ((le_max_left 2 _).trans ceiling)
  obtain ⟨c,K,hc,hc',hK,est⟩ := Split.rational_tests E p T g hp hi ceiling W
  rcases residual_dichotomy E p hp hi with full|⟨coprime,_⟩
  · have width := screened_ideal p d π E T hp hG hb size W ((cap p d π E hp sur hi size).trans h)
    have closed := Ideals.sufficient p d π E T hp hG hb hi
      ((Ideals.input_iff p d π E T hp hG hb).mpr width)
    obtain ⟨C,hC,image,n,order,big,use⟩ :=
      Application.tight p d π E T hp hG hb sur hi full closed
    have H : InertiaType π C n d := of_full hC order image
    have hn : p.val^(n+1) ≤ g := by
      rw [← order]
      exact (Nat.card_le_card_of_injective _ C.subtype_injective).trans size
    refine use 1 c (Harmonic.Pivot.cost p n * K) 1 one_pos hc hc'
      (mul_nonneg (Harmonic.Pivot.cost_pos p n).le hK) one_pos ?_
    apply site_rare_of_counts E p T hp hG d π F Limits.threshold 1 Limits.threshold_top
    filter_upwards [eventually_gt_atTop (1 : ℝ),est] with X hx e
    exact Split.reading_of_rational E p T g F Limits.threshold hb hp hi d π H
      (Nat.le_of_succ_le_succ big) hn hx e
  have iden : IdentityInput E p g := by
    refine ⟨_,_,F,Limits.threshold,T,hb,Limits.threshold_top,c,K,hc,hc',hK,?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ),est] with X hx e
    exact Split.identity_of_rational E p T g F Limits.threshold hb hp hi hx e
  have placed := placed_of_identity E p d hp hi hG π size coprime iden
  obtain ⟨_,_,J,B,S,_,covers,top,tests⟩ := silent_of_placed E p d hp hi hG π sur placed
  exact tight_of_silent E p d hp hi hG π J B S covers top tests

include hG sur hi size in
theorem uniform_ideal (W : IdealLaw (bound E p g)) :
    TightAt π (family E p d hp π) :=
  uniform_ideal_of_le p d π E hp hG sur hi size le_rfl W

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.uniform_ideal_of_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.uniform_ideal
