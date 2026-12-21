import Bridge.ProcyclicTiltPrimeFinite
import Bridge.ProcyclicTiltRecordLimit

/-!
# Only actual prefixes of good marked fields require an estimate
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial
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

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))

open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety

def Miss (C : Subgroup G) (δ X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  GoodSample E p S hp hG d π δ C X φ ∧ FrequencyFailure p d π E S hp hG hb X φ

variable [Nontrivial G] (sur : Function.Surjective π)
    (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)

include sur hi hf in
theorem restricted_tight (C : Subgroup G) (δ : ℝ)
    (h : rare (Miss p d π E S hp hG hb C δ))
    (tv : ∀ ε : ℝ, 0 < ε → rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬SiteSuccess E p S hp hG d π C δ ε X φ)) :
    TightAt π (family E p d hp π) := by
  refine Tilt.Record.tight_of_tv p d π E S hp hG hb sur hi hf ?_ C δ tv
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X =>
    @Finite.of_fintype _ (Tilt.Record.sample p hp hG X)
  apply ((tv 1 one_pos).union h).subset
  intro X φ fail
  by_cases hgood : GoodSample E p S hp hG d π δ C X φ
  · exact Or.inr ⟨hgood,fail⟩
  exact Or.inl (fun u => hgood u.choose)

include sur hi hf hb in
theorem same_type :
    ∃ C ∈ cyclicSubgroups G, C.map π = ⊤ ∧
    ∃ n : ℕ, Nat.card C = p.val^(n+1) ∧ d+1 ≤ n+1 ∧
    ∀ δ c L r : ℝ, 0 < δ → 0 < c → c ≤ 1 / 2 → 0 ≤ L → 0 < r →
      rare (EndpointFailure E p S hp hG d π C n δ c L r) →
      rare (Miss p d π E S hp hG hb C δ) →
      TightAt π (family E p d hp π) := by
  obtain ⟨C,hC,ht,n,hn,hk,tv⟩ := marked_site_sampling E p S hp hG d π hi sur hb
  refine ⟨C,hC,ht,n,hn,hk,?_⟩
  intro δ c L r hδ hc hc' hL hr fail bad
  exact restricted_tight p d π E S hp hG hb sur hi hf C δ bad (tv δ c L r hδ hc hc' hL hr fail)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.Miss
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.restricted_tight
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.same_type
