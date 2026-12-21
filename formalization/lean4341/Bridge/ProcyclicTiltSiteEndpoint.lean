import Bridge.ProcyclicTiltSiteLimit

/-!
# Width-one stability reduced to endpoint estimates and original-cell tests
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ} {C : Subgroup G} (φ : ↥(MarkedSpace G X))
    (A : Box.Silent X (reduced S (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)

local notation "f₀" => markFiber p S hp hG φ A
local notation "J₀" => activeSites E p S hp hG d π φ

open Margin ECPoints.PowerLocal.Conditioning ECPoints.Conductor.Primitive
open ECPoints.Global.RelativeVariety

variable [Nontrivial G]

include hG hb in
/-- A single choice of full projected cyclic inertia is enough at all accuracies. -/
theorem on_one_type (sur : Function.Surjective π)
    (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom) :
    ∃ C ∈ cyclicSubgroups G, C.map π = ⊤ ∧
    ∃ n : ℕ, Nat.card C = p.val^(n+1) ∧ d+1 ≤ n+1 ∧
    ∀ δ c K b : ℝ, 0 < δ → 0 < c → c ≤ 1 / 2 → 0 ≤ K → 0 < b →
      rare (EndpointFailure E p S hp hG d π C n δ c K b) →
      Histories p d π E S hp hG → TightAt π (family E p d hp π) := by
  obtain ⟨C,hC,top,n,hn,nd,law⟩ := marked_site_sampling E p S hp hG d π hi sur hb
  refine ⟨C,hC,top,n,hn,nd,?_⟩
  intro δ c K b hδ hc hc' hK hb' rare' tests
  exact tight_of_tv p d π E S hp hG hb sur hi hf tests C δ
    (law δ c K b hδ hc hc' hK hb' rare')

include hG hb in
theorem tight (sur : Function.Surjective π)
    (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)
    (tests : Histories p d π E S hp hG)
    (estimates : ∀ C ∈ cyclicSubgroups G, C.map π = ⊤ →
      ∀ n : ℕ, Nat.card C = p.val^(n+1) → d+1 ≤ n+1 →
      ∃ δ c K b : ℝ, 0 < δ ∧ 0 < c ∧ c ≤ 1 / 2 ∧ 0 ≤ K ∧ 0 < b ∧
        rare (EndpointFailure E p S hp hG d π C n δ c K b)) :
    TightAt π (family E p d hp π) := by
  obtain ⟨C,hC,top,n,hn,nd,law⟩ := on_one_type p d π E S hp hG hb sur hi hf
  obtain ⟨δ,c,K,b,hδ,hc,hc',hK,hb',rare'⟩ := estimates C hC top n hn nd
  exact law δ c K b hδ hc hc' hK hb' rare' tests

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.on_one_type
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.tight
