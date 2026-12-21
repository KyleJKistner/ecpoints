import Bridge.ProcyclicTiltSlotRates

/-!
# All admissible pairs are tested only against the actual prefix and its old classes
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

include ready in
theorem realize_pair (q : Nat.Primes) (g : G) (h : (q,g) ∈ (U₅)) :
    ∃ y ∈ (Z₅), ((H₂).schedule y).place i = q ∧ Tame.read y.val.val.val q = g := by
  obtain ⟨y,hy,he⟩ := extend p d π E S hp hG hb K x ready i ⟨(q,g),h⟩
  have e : (((H₂).schedule y).place i,Tame.read y.val.val.val (((H₂).schedule y).place i)) = (q,g) :=
    congrArg Subtype.val he
  have eq := Prod.mk.inj e
  exact ⟨y,hy,eq.1,(congrArg (Tame.read y.val.val.val) eq.1.symm).trans eq.2⟩

include ready in
theorem admissible_unramified (q : Nat.Primes) (g : G) (h : (q,g) ∈ (U₅)) :
    (∀ σ ∈ inertia q, (ξ₃) (North.loc q σ) = 1) ∧
    ∀ u ∈ (H₂).space i.val x, restrictAt E p q u ∈ unramifiedAt E p q := by
  obtain ⟨y,hy,rfl,_⟩ := realize_pair p d π E S hp hG hb K x ready i q g h
  exact ⟨Trial.prior_clear p d π E S hp hG hb K x i y hy,
    Trial.unramified_before p d π E S hp hG hb K x i y hy⟩

include ready in
theorem all_disjoint (q : Nat.Primes) (g : G) (h : (q,g) ∈ (U₅)) :
    q ∉ K.fixed ∧ ¬ q.val ∣ kwConductor (IntermediateField.fixedField (ξ₃).ker) := by
  let b := Function.update ((A₅) x) i (⟨(q,g),h⟩ : ↥(U₅))
  have away := not_retained p d π E S hp hG hb K x ready b i
  rw [show b i = (⟨(q,g),h⟩ : ↥(U₅)) from Function.update_self _ _ _] at away
  have hn : q ≠ p := fun e => ((eligibility p d π E S X K i).mp h).2.1
    (mem_union_left _ (mem_singleton.mpr e))
  have eq := (admissible_unramified p d π E S hp hG hb K x ready i q g h).1 _ (lift_mem q)
  exact ⟨away,q.property.coprime_iff_not_dvd.mp (coprime_minimum p hp
    (IsPGroup.of_card (Sampling.cyclic_card p (d+1))) ((R₃).prior_lc i)
    (prior_admits p d π E S hp hG hb K x i) q hn eq).symm⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.realize_pair
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.admissible_unramified
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.all_disjoint
