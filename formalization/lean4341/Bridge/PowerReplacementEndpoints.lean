import Bridge.PowerReplacementCeiling
import Bridge.PowerReplacementLogMass
import Bridge.PowerReplacementPrefixMass

/-!
# Bounded arithmetic endpoint estimates suffice for every completed row

The lower field and the supported degree-p² candidates are the only
fields tested. No prime counts beyond the original sample bound enter.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
open Positions Selmer.Support
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
open ConductorBands.SilentBand
namespace Split

variable {U : Type*} {good : ℕ → Prop}
  (F : BadFields U good) (cut : ℕ) (T : PrimeSet) (X : ℝ)
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (g : ℕ)

def main (X : ℝ) (i : ℕ) : ℚ :=
  rationalBase (primeMain (Intervals.b X i) - primeMain (Intervals.a X i))

/-- Error at the endpoints alone, for the bounded conductors used by the test. -/
def EndpointEstimates (c K : ℝ) : Prop :=
  ∀ i ∈ Intervals.indices X, ∀ n : ℕ, p.val^(n+1) ≤ g →
  ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X →
  (∀ u, F.bad u → cut ≤ F.disc u → ¬rad (F.support u) ∣ P) →
  ∀ L : IntermediateField ℚ QB, L = lower E p n ∨ Candidate E p n ({p} ∪ T) P L →
  ∀ t ∈ ({Intervals.a X i,Intervals.b X i} : Set ℝ),
    |cumulative p T L t - primeMain t| ≤ K * Sampling.endpointLoss c X t

variable (cutoff : ℝ → ℕ)

theorem through_of_endpoints {c K : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1 / 2) (hK : 0 ≤ K) :
    ∀ᶠ X : ℝ in atTop, EndpointEstimates F (cutoff X) T X E p g c K →
      ∀ i ∈ Intervals.indices X, ∀ n : ℕ, p.val^(n+1) ≤ g →
        Through F (cutoff X) ({p} ∪ T) X E p n (rawBand p T X i (main X i)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    logMass_from_endpoints (by norm_num : (0 : ℝ) < 1 / 20) hc hc' hK] with X hx hl
  intro h i hi n hn P hp hu safe
  obtain ⟨hm,ho,_,hb⟩ := endpoints hx hi
  let I := rawBand p T X i (main X i)
  have both (L : IntermediateField ℚ QB)
      (hL : L = lower E p n ∨ Candidate E p n ({p} ∪ T) P L) :
      I.enough L ∧ I.few L :=
    I.of_error L (hl (Intervals.a X i) (Intervals.b X i) (cumulative p T L)
      (I.count L) hm ho (geomEnd_succ _ _ _) hb
      (cumulative_diff p T L hx hi (main X i)) (h i hi n hn P hp hu safe L hL))
  exact ⟨(both _ (.inl rfl)).1, fun L hL => (both L (.inr hL)).2⟩

end Split
end ECPoints.PowerLocal.Replacement
#print axioms ECPoints.PowerLocal.Replacement.Split.through_of_endpoints
