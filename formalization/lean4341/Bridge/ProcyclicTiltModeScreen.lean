import Bridge.ProcyclicTiltModeSlot

/-!
# Screen the actual conductor once for every endpoint and every mode
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes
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


open ECPoints.Exclusion ECPoints.Drift
open ECPoints.Curve.Record (Cycle UnramClass classes)
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}
variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K
variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K)) (i : Fin K.m)
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "k₃" => PowerLocal.Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i
local notation "S₃" => (singleton p ∪ S : PrimeSet)
local notation "a₈" => Intervals.a X (K.band i)
local notation "b₈" => Intervals.b X (K.band i)

variable {D : ℕ} (cap : degreeCap E p d (Nat.card G) ≤ D) (W : RationalLaw D)

include hb in
theorem screened :
    ∀ᶠ Y : ℝ in atTop, ∀ [Fintype ↥(MarkedSpace G Y)] (K : Key G p d)
    (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := Y) K)),
    BoxReady Y (reduced S (markedCoordinates p hp hG x.val)) →
    ¬Exclusion.hit (W.family (S₃) ((two_le E p d (Nat.card G)).trans cap))
      (Limits.threshold Y) (kwConductor (fixedField x.val.val)) →
    ∀ i, Tests p d π E S hp hG hb K x i W.error := by
  filter_upwards [uniform E p d cap hp (S₃) W, eventually_ge_atTop (1 : ℝ)] with Y main hY
  intro _ K x ready safe i n order t ht
  obtain ⟨low,_,le,_⟩ := Interval.exact_interval p d π E S hp hG hb K x ready i
  have hlow : Selected.lower Y ≤ t := by
    rcases (Set.mem_insert_iff.mp ht) with e | e
    · exact e.symm ▸ low
    exact (Set.mem_singleton_iff.mp e).symm ▸ low.trans le
  have bound : (kwConductor (fixedField x.val.val) : ℝ) ≤ Y^2 :=
    le_trans (show (kwConductor (fixedField x.val.val) : ℝ) ≤ Y from x.val.property)
      (by nlinarith)
  have h (m : ℕ) := main _ (prior_admits p d π E S hp hG hb K x i).1 bound safe t hlow n
    (height_lt p d K i order) _ (PowerLocal.Pivot.degree_le_height p d π (K.C i) order)
    (PowerLocal.Pivot.degree_spec p d π (K.C i)).1 K.fixed _
    (((panel p d π E S hp hG hb K).schedule x).prior_lc i) (m := m)
  exact ⟨h 0 (by decide) _ (no_classes p d π E S hp hG hb K x i),
    fun w z hz => h 2 le_rfl z (two_classes p d π E S hp hG hb K x i w z hz)⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.screened
