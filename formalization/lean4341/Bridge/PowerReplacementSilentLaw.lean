import Bridge.PowerReplacementSilentRestore
import Bridge.PowerReplacementSilentRestriction
import Bridge.PowerReplacementSilentExcess
import Bridge.HaarFiniteMarkedSiteTV

/-!
# The first-silent law controls assigned-label excess

The projected agreement is pointwise at every retained positive-width
prime outside the fixed exceptional set. Thus the comparison uses the
total variation of the actual marked redraw.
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


open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
variable (x : P.Draw y odd)
  (hG : IsPGroup p.val G) (T : PrimeSet) (φ : ↥(MarkedSpace G X))
  (hb : ∀ r, bad E p r → r ∈ ({p} ∪ T : PrimeSet))
  (eq : φ.val.val = P.assembled y odd x)

local notation "S₁" => ArrayData.sites (RankStratum.A (J.model y odd)) (RankStratum.I (J.model y odd)) (P.core y odd x)
local notation "S₂" => activeSites E p T odd hG d ℓ φ


open Conditioning

namespace First
variable {P y odd hG T φ}
  {A : Box.Silent X (Tame.reduced T (Tame.markedCoordinates p odd hG φ)) (width E p) P.sub}
  (hf : P.First A)

theorem draw_reading (v : A.Fiber) :
    P.restrict y odd x hG T φ hb eq (P.result y odd (P.core y odd x) (hf.draw v)) =
      siteReading E p T odd hG d ℓ φ A v := by
  funext q
  unfold siteReading frobValues
  rw [hf.restore x eq v]
  exact (P.value y odd (x.1,hf.draw v)
    ⟨q.val,((P.projected_sites y odd x hG T φ hb eq q.val).mp q.property).1⟩).symm

include hf in
theorem prob_reading (b : Sampling.Reading p (d+1) (S₂)) :
    prob (fun u => P.restrict y odd x hG T φ hb eq (P.result y odd (P.core y odd x) u) = b) =
      prob (fun ψ : ↥(Set.range (Tame.markFiber p T odd hG φ A)) =>
        frobValues E p T odd hG d ℓ φ ψ.val = b) := by
  refine (prob_equiv hf.draw _).symm.trans ?_
  simp_rw [hf.draw_reading x hb eq]
  exact siteReading_prob E p T odd hG d ℓ φ A b

include hf hb eq in
theorem variation :
    P.variation y odd (P.core y odd x) (slack p d T) ≤
      siteTV E p T odd hG d ℓ φ A := by
  have : Nonempty P.Pair := ⟨x.2⟩
  have hcard : (Fintype.card (Sampling.Reading p (d+1) (S₂)) : ℝ) =
      ((p.val : ℝ)^(d+1))^(S₂).card := by
    rw [← Nat.card_eq_fintype_card,Sampling.reading_card,Nat.cast_pow,Nat.cast_pow]
  refine (P.variation_le y odd (P.core y odd x) (slack p d T)
    (P.restrict y odd x hG T φ hb eq) (P.label_bound y odd x hG T φ hb eq)).trans_eq ?_
  unfold siteTV
  simp_rw [hf.prob_reading x hb eq,hcard]

end First

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.First.draw_reading
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.First.prob_reading
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.First.variation
