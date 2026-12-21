import Bridge.ProcyclicTiltSlotSupport
import Bridge.ProcyclicTiltEndpointCount
import Bridge.PowerThinScale

/-!
# Uniform vector size and interval growth on retained histories
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval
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
    {X : ℝ}

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)
local notation "D₂" => Tilt.Record.block p d π E S hp hG hb (X := X) K
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "P₃" => Schedule.place (R₃)

open ECPoints.Drift
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val))) (i : Fin K.m)
local notation "A₅" => assignment p d π E S hp hG hb K
local notation "F₃" => Slot.factor p d π E S X K
local notation "e₄" => rectangle p d π E S hp hG hb K x ready
local notation "U₅" => choices p d π E S X K i
local notation "Z₅" => prefixCell p d π E S hp hG hb K x i
local notation "D₅" => OptionAt p d π E S X K
local notation "k₃" => Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i

local notation "a₈" => Intervals.a X (K.band i)
local notation "b₈" => Intervals.b X (K.band i)
local notation "C₈" => ((Finset.card (insert p S)) : ℝ)
local notation "θ₈" => probability p d π (K.C i)

include ready in
theorem retained_bound :
    (K.fixed.card : ℝ) ≤ (Real.log (Real.log X))^2 + C₈ := by
  let A := Box.candidates (MarkedData.width E p) π (r₃)
  have sub : K.fixed ⊆ A ∪ insert p S := by
    intro q hq
    rcases (Trial.retained_rule p d π E S hp hG hb K x q).mp hq with h|h
    · exact mem_union_right _ (by simpa only [singleton_union] using h)
    by_cases hq' : q ∈ ({p} ∪ S : PrimeSet)
    · exact mem_union_right _ (by simpa only [singleton_union] using hq')
    apply mem_union_left
    exact ((reads_marked p S hp hG x.val).active_iff p d π hG E hb hq').mp h.1
  have le : K.fixed.card ≤ (r₃).1.val.primeFactors.card + (insert p S : PrimeSet).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (candidates_card_le _ _ _) _))
  have hc : (K.fixed.card:ℝ) ≤ ((r₃).1.val.primeFactors.card:ℝ) + C₈ := by
    exact_mod_cast le
  exact hc.trans (add_le_add ready.few le_rfl)

theorem occupied : K.band i ∈ Box.occupied X (r₃) :=
  (Box.mem_occupied X (r₃)).mpr ⟨Slot.band_index p d π E S hp hG hb K x i,
    (P₃) i,Slot.covers p d π E S hp hG hb K x i,((draw p d π E S hp hG hb K x).slot i).2⟩

include ready in
theorem exact_interval :
    Selected.lower X ≤ (a₈) ∧ (b₈) = (1 + (Real.log X)⁻¹ ^ 2) * (a₈) ∧ (a₈) ≤ (b₈) ∧
      (b₈) ≤ X := by
  obtain ⟨h,_,le,up⟩ := Replacement.Split.endpoints ready.large
    (Slot.band_index p d π E S hp hG hb K x i)
  exact ⟨h,geomEnd_succ _ _ _,le,up⟩

include ready in
theorem automatic_growth (th : Thin.all_occupied X (r₃)) :
    ((b₈) - (a₈)) / Real.log X ≤ Thin.center X (b₈) - Thin.center X (a₈) :=
  Thin.growth ready.large (th _ (occupied p d π E S hp hG hb K x i))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.retained_bound
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.occupied
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.exact_interval
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.automatic_growth
