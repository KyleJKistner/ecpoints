import Bridge.PowerPairPacket

/-!
# Screened estimates at all reached switch positions

One error allowance tends to zero uniformly in the partition and the
failure event. The event can range over any number of reached prefixes.
Each right support must come from the second draw. No later right labels
occur in the certificate for a reached prefix.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open Selmer.Support
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  {X : ℝ}

open ECPoints.Conductor.HaarFinite.PairSchedule

variable [Nontrivial G] (E : WeierstrassCurve ℚ) [E.IsElliptic]
  {D : ℕ} (W : RationalLaw D) (S : Finset Nat.Primes) (hD : 2 ≤ D) (g : ℕ)

include hp hG in
theorem trials :
    ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ X : ℝ in atTop,
      ∀ [Fintype ↥(MarkedSpace G X)] {I : Type} (tag : ↥(MarkedSpace G X) → I)
        (fail : ↥(MarkedSpace G X) × ↥(MarkedSpace G X) → Prop),
      (∀ a b, tag a = tag b → Packet.screened W S hD g E p X →
        (∀ R : Finset Nat.Primes, (∀ v ∈ R, v.val ∣ kwConductor (fixedField b.val)) →
          clear (W.family S hD) Limits.threshold X (charge a R)) → ¬fail (a,b)) →
      ∑ r ∈ Finset.univ.filter fail, redraw tag r ≤ err X := by
  obtain ⟨err,herr,h⟩ := prefixes p hp hG (W.family S hD) Limits.threshold Limits.threshold_top
  refine ⟨err,herr,?_⟩
  filter_upwards [h,Packet.eventually_screened W S hD g E p] with X hx hc
  intro _ I tag fail pass
  apply hx tag fail
  exact fun a b hab ok => pass a b hab hc fun R hR => ok _ (charge_dvd a b R hR)

end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.trials
