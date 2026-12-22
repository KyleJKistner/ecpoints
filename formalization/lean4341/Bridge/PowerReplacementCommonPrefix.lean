import Bridge.PowerPairSupport
import Bridge.CommonHistoryIdealScreen

/-!
# A single exceptional-prefix charge for the ordinary prime-ideal law

The full product is used only on the already completed pair. The cost
is uniform in the adaptive trial history and in the choice of partition.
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

variable {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
  (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  {D : ℕ} (W : IdealLaw D) (S : Finset Nat.Primes) (hD : 2 ≤ D)

open ECPoints.Conductor.HaarFinite.PairSchedule

include hp hG in
theorem ideal_prefixes :
    ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ X : ℝ in atTop,
      ∀ [Fintype ↥(MarkedSpace G X)] {I : Type} (tag : ↥(MarkedSpace G X) → I),
      ∑ z ∈ Finset.univ.filter (fun z : ↥(MarkedSpace G X) × ↥(MarkedSpace G X) =>
        ∃ R : Finset Nat.Primes, (∀ v ∈ R, v.val ∣ kwConductor (fixedField z.2.val)) ∧
          ¬ clear (W.family S hD) Limits.threshold X (charge z.1 R)), redraw tag z ≤ err X := by
  obtain ⟨err,herr,h⟩ := prefixes p hp hG (W.family S hD) Limits.threshold Limits.threshold_top
  refine ⟨err,herr,?_⟩
  filter_upwards [h] with X hx
  intro _ I tag
  apply hx tag
  rintro a b _ ok ⟨R,hR,bad⟩
  exact bad (ok _ (charge_dvd a b R hR))

include hp hG in
theorem ideal_trials (E : WeierstrassCurve ℚ) [E.IsElliptic] (g d₀ : ℕ) (C : ℝ) :
    ∃ err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ X : ℝ in atTop,
      ∀ [Fintype ↥(MarkedSpace G X)] {I : Type} (tag : ↥(MarkedSpace G X) → I)
        (fail : ↥(MarkedSpace G X) × ↥(MarkedSpace G X) → Prop),
      (∀ a b, tag a = tag b → Packet.IdealReady W S hD g d₀ C E p X →
        (∀ R : Finset Nat.Primes, (∀ v ∈ R, v.val ∣ kwConductor (fixedField b.val)) →
          clear (W.family S hD) Limits.threshold X (charge a R)) → ¬fail (a,b)) →
      ∑ r ∈ Finset.univ.filter fail, redraw tag r ≤ err X := by
  obtain ⟨err,herr,h⟩ := prefixes p hp hG (W.family S hD) Limits.threshold Limits.threshold_top
  refine ⟨err,herr,?_⟩
  filter_upwards [h,Packet.ideal_ready W S hD g d₀ C E p] with X hx hc
  intro _ I tag fail pass
  apply hx tag fail
  exact fun a b hab ok => pass a b hab hc fun R hR => ok _ (charge_dvd a b R hR)

end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.ideal_prefixes
#print axioms ECPoints.Exclusion.Pair.ideal_trials
