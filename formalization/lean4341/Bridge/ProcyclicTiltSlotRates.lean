import Bridge.ProcyclicTiltSlotPrefix

/-!
# The two conditional trial probabilities on actual intervals
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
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
variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val))) (i : Fin K.m)
local notation "A₅" => assignment p d π E S hp hG hb K
local notation "F₃" => Slot.factor p d π E S X K
local notation "e₄" => rectangle p d π E S hp hG hb K x ready
local notation "U₅" => choices p d π E S X K i
local notation "Z₅" => prefixCell p d π E S hp hG hb K x i
local notation "D₅" => OptionAt p d π E S X K
local notation "k₃" => Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i
open ECPoints.Curve.Record (Cycle classes values BaseGal)
open ECPoints.Curve.Record.Kummer (pair)
open OAI.NumberTheory.RankCircuits.XL Reef

def hit (k : ℕ) (ξ : GQ →* Sampling.Cyclic p (d+1)) (r : Nat.Primes × G) : Prop :=
  Effective p (d+1) k (ξ (North.loc r.1 (North.frob r.1)))

def pairHit (k : ℕ) (ξ : GQ →* Sampling.Cyclic p (d+1)) (z : Fin 2 → Cycle E p)
    (r : Nat.Primes × G) : Prop :=
  hit p d k ξ r ∧ Vanish E p z (North.loc r.1 (North.frob r.1))

include ready in
theorem hit_rate : rate (Z₅) ((H₂).hit i) =
    rate (U₅) (hit p d (k₃) (ξ₃)) :=
  conditional p d π E S hp hG hb K x ready i _ _
    (fun y hy => Trial.active_iff p d π E S hp hG hb K x i y hy)

include ready in
theorem joint_rate (w : (H₂).Witness i x) (z : Fin 2 → Cycle E p) (hz : classes E p z = w.pair) :
    rate (Z₅) ((H₂).joint w) =
      rate (U₅) (pairHit p d E (k₃) (ξ₃) z) := by
  apply conditional p d π E S hp hG hb K x ready i
  intro y hy
  have h := Trial.joint_iff p d π E S hp hG hb K x i y hy w z hz 1
  rw [one_mul,inv_one,mul_one] at h
  exact h

/-- Both numerators use the complete set of eligible pairs. One witness
suffices for the second test. There is no second test below dimension two. -/
def Pass : Prop :=
  |rate (U₅) (hit p d (k₃) (ξ₃)) - probability p d π (K.C i)| ≤ precision p d ∧
    (2 ≤ (H₂).height i.val x → ∃ (w : (H₂).Witness i x) (z : Fin 2 → Cycle E p),
      classes E p z = w.pair ∧
      rate (U₅) (pairHit p d E (k₃) (ξ₃) z) ≤ probability p d π (K.C i) /
        (p.val:ℚ)^2 + precision p d)

include ready in
theorem trial_iff : trial p d π E S hp hG hb K x i ↔ Pass p d π E S hp hG hb K x i := by
  rw [trial,Pass,hit_rate p d π E S hp hG hb K x ready i]
  apply and_congr Iff.rfl
  constructor
  · intro tests ht
    obtain ⟨w,hw⟩ := tests ht
    obtain ⟨z,hz,_⟩ := Trial.cycles_of_witness p d π E S hp hG hb K x i w
    rw [joint_rate p d π E S hp hG hb K x ready i w z hz] at hw
    exact ⟨w,z,hz,hw⟩
  · intro tests ht
    obtain ⟨w,z,hz,hw⟩ := tests ht
    rw [← joint_rate p d π E S hp hG hb K x ready i w z hz] at hw
    exact ⟨w,hw⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.hit_rate
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.joint_rate
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.Pass
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.trial_iff
