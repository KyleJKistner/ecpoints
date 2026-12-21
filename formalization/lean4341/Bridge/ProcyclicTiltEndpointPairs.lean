import Bridge.ProcyclicTiltEndpointScope

/-!
# Cumulative marked counts with closed upper endpoints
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
    (X : ℝ) (K : Key G p d) (i : Fin K.m)

variable (r : Nat.Primes × G → Prop)
local notation "U₅" => Slot.choices p d π E S X K i
local notation "a₈" => Intervals.a X (K.band i)
local notation "b₈" => Intervals.b X (K.band i)

/-- This event excludes only the fixed exceptional primes and uses the
actual retained vector of the selected slot. -/
def eligible (a : Nat.Primes × G) : Prop :=
  a.2 ∈ Tame.labels G ({p} ∪ S) a.1 ∧ Slot.tag p d π E K i a.1 a.2

def below (t : ℝ) : Finset (Nat.Primes × G) :=
  ((rationalBelow t) ×ˢ univ).filter (fun a => eligible p d π E S K i a ∧ r a)

local notation "W₅" => below p d π E S K i r

theorem mem_below {t : ℝ} (ht : 0 ≤ t) (a : Nat.Primes × G) :
    a ∈ (W₅) t ↔ (a.1.val : ℝ) ≤ t ∧ eligible p d π E S K i a ∧ r a := by
  simp only [below,mem_filter,mem_product,mem_univ,and_true,mem_rationalBelow _ ht]

theorem below_mono : Monotone (W₅) := by
  intro u v le a ha
  obtain ⟨z,t⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨rationalBelow_mono le (mem_product.mp z).1,mem_univ _⟩,t⟩

theorem difference (ha : 0 ≤ (a₈)) (hab : (a₈) ≤ (b₈)) :
    (U₅).filter r = (W₅) (b₈) \ (W₅) (a₈) := by
  ext a
  rw [Finset.mem_sdiff,mem_below _ _ _ _ _ _ _ _ (ha.trans hab),mem_below _ _ _ _ _ _ _ _ ha,
    mem_filter,Slot.choices,Box.mem_intervalPairs]
  change (((a₈) < (a.1.val:ℝ) ∧ (a.1.val:ℝ) ≤ (b₈)) ∧ eligible p d π E S K i a) ∧ r a ↔ _
  refine ⟨fun ⟨⟨⟨lo,up⟩,ok⟩,P⟩ => ⟨⟨up,ok,P⟩,fun y => lo.not_ge y.1⟩,?_⟩
  rintro ⟨⟨up,ok,P⟩,bad⟩
  exact ⟨⟨⟨lt_of_not_ge (fun h => bad ⟨h,ok,P⟩),up⟩,ok⟩,P⟩

def cumulative (t : ℝ) : ℝ := ((W₅) t).card

theorem count_diff (ha : 0 ≤ (a₈)) (hab : (a₈) ≤ (b₈)) :
    cumulative p d π E S K i r (b₈) - cumulative p d π E S K i r (a₈) =
      ((U₅).filter r).card := by
  have h := below_mono p d π E S K i r hab
  rw [cumulative,cumulative,difference _ _ _ _ _ _ _ _ _ ha hab,
    card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.mem_below
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.below_mono
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.difference
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.count_diff
