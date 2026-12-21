import Bridge.HaarFiniteAllCounts
import Bridge.HaarFiniteProductCell

/-!
# An actual occupied site for the pivot

The pivot in the marked field is read on the same reduced tame
sample that supports the box law. It belongs to a complete interval.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top

variable {G : Type} [CommGroup G] [Fintype G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G)
    {n : ℕ} (order : Nat.card C = p.val^(n+1))


open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box
attribute [local instance] isGalois_fixedField

def PivotSite {S : PrimeSet} {Y : ℝ} (C : Subgroup G) (X : ℝ)
    (x : Sample G S Y) (i : ↥(occupied X x)) : Prop :=
  MarkedData.width E p (occupant X x i) = 0 ∧
    Subgroup.zpowers (Split.value x (occupant X x i)) = C

include hC in
theorem pivot_occupant {X : ℝ} (φ : ↥(MarkedSpace G X)) {q : Nat.Primes}
    (hr : BoxReady X (reduced T (markedCoordinates p hp hG φ)))
    (hq : pivotAt E p T C X φ.val q) :
    let x := reduced T (markedCoordinates p hp hG φ)
    ∃ i : ↥(occupied X x), occupant X x i = q ∧ PivotSite E p C X x i := by
  intro x
  obtain ⟨hout,⟨⟨i,hi,hq'⟩,hw⟩,heq⟩ := hq
  rw [marked_reduced_inertia p T hp hG φ hout] at heq
  have hs : q ∈ Split.support x := (Split.value_ne_one_iff x q).mp fun h =>
    CyclicLabels.test_one_false q hC (fun q => MarkedData.width E p q = 0)
      ⟨hw,(congrArg Subgroup.zpowers h).symm.trans heq⟩
  let j : ↥(occupied X x) := ⟨i,(mem_occupied X x).mpr ⟨hi,q,hs,hq'⟩⟩
  have e := occupant_eq X x hr.simple j hs hq'
  refine ⟨j,e,?_⟩
  rw [PivotSite,e]
  exact ⟨hw,heq⟩

theorem occupant_pivot {X : ℝ} (φ : ↥(MarkedSpace G X))
    (i : ↥(occupied X (reduced T (markedCoordinates p hp hG φ))))
    (hi : PivotSite E p C X (reduced T (markedCoordinates p hp hG φ)) i) :
    pivotAt E p T C X φ.val
      (occupant X (reduced T (markedCoordinates p hp hG φ)) i) := by
  let x := reduced T (markedCoordinates p hp hG φ)
  have ho := occupant_spec X x i
  have hout := Split.outside x ho.1
  refine ⟨hout, ⟨⟨i.val,occupied_subset X x i.property,ho.2⟩,hi.1⟩,?_⟩
  exact (marked_reduced_inertia p T hp hG φ hout).trans hi.2

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.pivot_occupant
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.occupant_pivot
