import Bridge.ProcyclicTiltRecordOrder
import Bridge.ProcyclicTiltRecordSort
import Bridge.ProcyclicTiltSiteChosen

/-!
# The canonical slot list of every actual marked field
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
    {X : ℝ} (φ : ↥(MarkedSpace G X))

local notation "Q₂" => Site.selected p d π E S hp hG φ
local notation "J₂" => activeSites E p S hp hG d π φ
local notation "w₂" => Pivot.degree p d π ∘ inertiaType φ.val

local instance primeOrder : LinearOrder Nat.Primes :=
  inferInstanceAs (LinearOrder {q : ℕ // Nat.Prime q})

def slots : Slots p (Q₂).card where
  prime := enumerate (Q₂) (w₂)
  distinct := enumerate_distinct (Q₂) (w₂)
  away := fun i h => ((Site.mem_selected p d π E S hp hG hb φ _).mp
    (enumerate_mem (Q₂) (w₂) i)).1 (mem_union_left _ (mem_singleton.mpr h))

local notation "L₂" => slots p d π E S hp hG hb φ

theorem range_slots : Set.range (L₂).prime = (↑(Q₂) : Set Nat.Primes) :=
  enumerate_range (Q₂) (w₂)

theorem sorted : Antitone ((L₂).power φ.val d π) := enumerate_order (Q₂) (w₂)

theorem ties {i j : Fin (Q₂).card} (h : i < j)
    (e : (L₂).power φ.val d π i = (L₂).power φ.val d π j) :
    ((L₂).prime i).val < ((L₂).prime j).val :=
  enumerate_tie (Q₂) (w₂) h e

theorem member (i : Fin (Q₂).card) :
    (L₂).prime i ∉ ({p} ∪ S : PrimeSet) ∧
    (Intervals.selected X ((L₂).prime i) ∧ MarkedData.width E p ((L₂).prime i) = 1) ∧
    inertiaType φ.val ((L₂).prime i) ∈ Margin.active π :=
  (Site.mem_selected p d π E S hp hG hb φ _).mp (enumerate_mem (Q₂) (w₂) i)

def arrange : Schedule p d (π.comp φ.val.val) (Fin (Q₂).card) :=
  (L₂).build hG φ.val d π (sorted p d π E S hp hG hb φ)

/-- This key retains the whole interval, never the exact selected prime. -/
def intervalIndex (i : Fin (Q₂).card) : ℕ :=
  ((member p d π E S hp hG hb φ i).2.1.1).choose

theorem interval_spec (i : Fin (Q₂).card) :
    intervalIndex p d π E S hp hG hb φ i ∈ Intervals.indices X ∧
    Box.interval X (intervalIndex p d π E S hp hG hb φ i) ((L₂).prime i) :=
  ((member p d π E S hp hG hb φ i).2.1.1).choose_spec

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.range_slots
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.sorted
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.ties
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.member
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.arrange
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.interval_spec
