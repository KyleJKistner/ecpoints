import Bridge.ProcyclicTiltSlotOrder

/-!
# Exactly the eligible marked pairs for a single slot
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
    (X : ℝ) (K : Key G p d) (i : Fin K.m)
local notation "D₀" => ECPoints.PowerLocal.Replacement.Orientation.conductor

/-- The full projected evaluations at retained primes are fixed, including
the exceptional primes and p. No trial frequency is built into eligibility. -/
def tag (q : Nat.Primes) (g : G) : Prop :=
  MarkedData.width E p q = 1 ∧ Subgroup.zpowers g = K.C i ∧
  ∃ h : orderOf g ∣ q.val - 1, ∀ v : ↥K.fixed,
    π ((D₀).factor q g h (North.loc v.val (North.frob v.val))) = K.labels i v

def choices := Box.intervalPairs G ({p} ∪ S) X (K.band i) (tag p d π E K i)

abbrev OptionAt := ↥(choices p d π E S X K i)

abbrev Assignment := ∀ j, OptionAt p d π E S X K j

theorem eligibility {q : Nat.Primes} {g : G} :
    (q,g) ∈ choices p d π E S X K i ↔
    Box.interval X (K.band i) q ∧ q ∉ ({p} ∪ S : PrimeSet) ∧
    g ≠ 1 ∧ orderOf g ∣ q.val-1 ∧ tag p d π E K i q g := by
  rw [choices,mem_intervalPairs]
  change (_ ∧ g ∈ Tame.labels G ({p} ∪ S) q ∧ _) ↔ _
  by_cases h : q ∈ ({p} ∪ S : PrimeSet)
  · rw [Tame.labels,ite_eq_left h]
    exact ⟨fun b => False.elim (notMem_empty _ b.2.1),fun b => False.elim (b.2.1 h)⟩
  simp only [Tame.labels,h,↓reduceIte,tameInertiaElems,mem_filter,mem_univ,true_and,
    not_false_eq_true,and_assoc]

variable (a : OptionAt p d π E S X K i)

theorem valid : Box.interval X (K.band i) a.val.1 ∧ a.val.1 ∉ ({p} ∪ S : PrimeSet) ∧
    a.val.2 ≠ 1 ∧ orderOf a.val.2 ∣ a.val.1.val-1 ∧ tag p d π E K i a.val.1 a.val.2 :=
  (eligibility p d π E S X K i).mp a.property

def factor : GQ →* G :=
  (D₀).factor a.val.1 a.val.2 (valid p d π E S X K i a).2.2.2.1

theorem factor_read :
    Tame.read (factor p d π E S X K i a) a.val.1 = a.val.2 :=
  Replacement.Orientation.read_factor _ _ _

theorem factor_label (v : ↥K.fixed) :
    π (factor p d π E S X K i a (North.loc v.val (North.frob v.val))) = K.labels i v :=
  ((valid p d π E S X K i a).2.2.2.2.2.2.choose_spec) v

theorem factor_lc : IsLocallyConstant (factor p d π E S X K i a) :=
  (D₀).factor_lc _ _ _

theorem factor_off (q : Nat.Primes) (hq : q ≠ a.val.1)
    (g : GLoc q) (hg : g ∈ inertia q) :
    factor p d π E S X K i a (North.loc q g) = 1 :=
  (D₀).away _ _ _ q hq g hg

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.eligibility
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.factor_read
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.factor_label
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.factor_lc
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.factor_off
