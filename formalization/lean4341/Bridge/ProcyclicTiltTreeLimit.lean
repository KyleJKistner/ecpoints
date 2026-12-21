import Bridge.ProcyclicTiltTreeMarked
import Bridge.ProcyclicTiltSiteEndpoint

/-!
# The two original tests and first-site TV imply width-one stability
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree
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

open ECPoints.Drift ECPoints.PowerLocal.Conditioning ECPoints.Conductor.Primitive
open ECPoints.Global.RelativeVariety

/-- One subset of exceptions suffices. On every record which contains a
survivor the tests use the full prefix, including later losses. -/
structure Input (X ε : ℝ) where
  [finite : Fintype ↥(MarkedSpace G X)]
  Y : Type
  record : ↥(MarkedSpace G X) → Y
  good : ↥(MarkedSpace G X) → Prop
  loss : prob (fun x => ¬good x) < ε
  valid : ∀ x, good x → Prepared p d π E S hp hG record good x

def Tests : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, Nonempty (Input p d π E S hp hG X ε)

include hb in
theorem histories (hi : (residual E p).IsIrreducible)
    (tests : Tests p d π E S hp hG) :
    Site.Histories p d π E S hp hG := by
  intro ε hε
  filter_upwards [tests (ε/2) (by positivity)] with X h
  let I := h.some
  let _ := I.finite
  refine ⟨⟨I.Y,I.record,I.good,?_⟩⟩
  have le : prob (fun x => ¬ Site.Original p d π E S hp hG I.record I.good x) ≤
      prob (fun x => ¬I.good x) :=
    prob_le_of_imp fun x no ok =>
      no (original p d π E S hp hG hb I.record I.good x hi (I.valid x ok))
  linarith only [le,I.loss]

variable [Nontrivial G]
include hb in
theorem tight_of_tv (sur : Function.Surjective π)
    (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)
    (tests : Tests p d π E S hp hG)
    (C : Subgroup G) (δ : ℝ)
    (tv : ∀ ε : ℝ, 0 < ε → rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬SiteSuccess E p S hp hG d π C δ ε X φ)) :
    TightAt π (family E p d hp π) :=
  Site.tight_of_tv p d π E S hp hG hb sur hi hf
    (histories p d π E S hp hG hb hi tests) C δ tv

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Tests
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.histories
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.tight_of_tv
