import Bridge.ProcyclicTiltRecordTests

/-!
# An explicit frequency exception on MarkedSpace suffices in the full-image branch
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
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

open ECPoints.Drift ECPoints.PowerLocal.Conditioning ECPoints.Conductor.Primitive
open ECPoints.Global.RelativeVariety

abbrev sample (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) (X : ℝ) :
    Fintype ↥(MarkedSpace G X) := by
  have : Finite (Characters G X) := finite_characters p hp hG X
  have : Finite ↥(MarkedSpace G X) :=
    Finite.of_injective _ (markedEquiv p hp hG X).injective
  exact Fintype.ofFinite _

/-- Every prefix tested in this event belongs to this very marked draw. -/
def FrequencyFailure (X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  let _ := sample p hp hG X
  ¬passes p d π E S hp hG hb φ

theorem tests (h : rare (FrequencyFailure p d π E S hp hG hb)) :
    Tree.Tests p d π E S hp hG := by
  intro ε hε
  unfold rare at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with X hX
  let _ := sample p hp hG X
  exact ⟨⟨Key G p d,readKey p d π E S hp hG hb, (fun x => passes p d π E S hp hG hb x),hX,
    fun x _ => passes_prepared p d π E S hp hG hb x⟩⟩

theorem histories (hi : (residual E p).IsIrreducible)
    (h : rare (FrequencyFailure p d π E S hp hG hb)) :
    Site.Histories p d π E S hp hG :=
  Tree.histories p d π E S hp hG hb hi (tests p d π E S hp hG hb h)

theorem tight_of_tv [Nontrivial G] (sur : Function.Surjective π)
    (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)
    (h : rare (FrequencyFailure p d π E S hp hG hb))
    (C : Subgroup G) (δ : ℝ)
    (tv : ∀ ε : ℝ, 0 < ε → rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬SiteSuccess E p S hp hG d π C δ ε X φ)) :
    TightAt π (family E p d hp π) :=
  Site.tight_of_tv p d π E S hp hG hb sur hi hf
    (histories p d π E S hp hG hb hi h) C δ tv

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.FrequencyFailure
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.tests
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.histories
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.tight_of_tv
