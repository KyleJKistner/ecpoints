import Bridge.PowerReplacementSilentLaw
import Bridge.PowerReplacementSilentAnchor
import Bridge.HaarFiniteSiteSampling

/-!
# From first-silent site success to the entire band

The original exceptional probability is charged only on retained
marks. The enlarged comparison budget uses a fixed factor depending
on the quotient, p, and the primes excluded in advance.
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
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand
variable (P : J.SilentBand) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
variable {X : ℝ}


open Conditioning ECPoints.Curve.Sampling.Moments.Counts.Harmonic

namespace Live
variable {P y odd} (h : P.Live y odd X)
  (hG : IsPGroup p.val G) (T : PrimeSet)
  (hb : ∀ r, bad E p r → r ∈ ({p} ∪ T : PrimeSet))
  (ha : P.Anchored y odd hG T X) (δ ε : ℝ)

include hb ha in
theorem site_small (x : P.Draw y odd)
    (ok : SiteSuccess E p T odd hG d ℓ P.sub δ ε X (h.mark x)) :
    P.variation y odd (P.core y odd x) (slack p d T) ≤ ε := by
  obtain ⟨b,tv⟩ := ok
  let A := GoodSample.silent E p T odd hG d ℓ b
  have hf : P.First A := P.anchored_first y odd hG T (h.mark x) A ha ⟨x,rfl⟩
  exact (hf.variation x hb (h.mark_val x)).trans tv.le

include h hb ha in
theorem site_excess (unif : (J.model y odd).A.Counting) (he : 0 ≤ ε) :
    (P.excess y odd hG X (slack p d T) : ℝ) ≤
      ε * ((P.weight y odd X * (J.model y odd).weight : ℚ) : ℝ) +
        prob (fun φ => P.keep y odd X φ ∧ ¬SiteSuccess E p T odd hG d ℓ P.sub δ ε X φ) :=
  h.excess_le hG (slack p d T) ε _ (h.site_small hG T hb ha δ ε) unif he

end Live

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.site_small
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.site_excess
