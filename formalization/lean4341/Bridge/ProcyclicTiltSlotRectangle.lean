import Bridge.ProcyclicTiltSlotSorted
import Bridge.ProcyclicTiltSlotSweep
import Bridge.ProcyclicTiltSlotRecover

/-!
# The real marked record fibre is a product of feasible intervals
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
variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val)))
    (b : Assignment p d π E S X K)
local notation "V₀" => Slot.valid p d π E S X K
local notation "W₀" => draw p d π E S hp hG hb K x
local notation "N₄" => kwConductor (IntermediateField.fixedField K.seed.ker)

local notation "a₃" => assignment p d π E S hp hG hb K x
local notation "F₃" => Slot.factor p d π E S X K
local notation "D₀" => ECPoints.PowerLocal.Replacement.Orientation.conductor


local notation "φ₄" => assembled p d π E S K b
local notation "y₄" => redraw p d π E S hp hG hb K x ready b
local notation "L₄" => placement p d π E S hp hG hb K x ready b

theorem redraw_matches : Matches p d π E S hp hG (y₄) K (L₄) := by
  refine ⟨sweep p d π E S hp hG hb K x ready b,sort_order p d π E S hp hG hb K x ready b,
    sort_ties p d π E S hp hG hb K x ready b,exterior p d π E S hp hG hb K x ready b,
    (mark_seed p d π E S hp hG hb K x ready b).symm,
    fun i => ⟨((W₀).slot i).1,(V₀ i (b i)).1⟩,
    fun i => (mark_subgroup p d π E S hp hG hb K x ready b i).symm,?_⟩
  intro i v
  rw [mark_part]
  exact (factor_label p d π E S X K i (b i) v).symm

theorem matching :
    readKey p d π E S hp hG hb (y₄) = K ∧
      ∀ y : ↥(D₂), y.val = (y₄) → ((draw p d π E S hp hG hb K y).schedule.place = (L₄).prime) :=
  recognition p d π E S hp hG hb (y₄) K (L₄) ready.large
    (redraw_matches p d π E S hp hG hb K x ready b)

def realization : ↥(D₂) :=
  ⟨(y₄),mem_filter.mpr ⟨mem_univ _,(matching p d π E S hp hG hb K x ready b).1⟩⟩

local notation "Z₄" => realization p d π E S hp hG hb K x ready b

theorem restore : assignment p d π E S hp hG hb K (Z₄) = b := by
  funext i
  apply Subtype.ext
  have e := (matching p d π E S hp hG hb K x ready b).2 (Z₄) rfl
  change (((draw p d π E S hp hG hb K (Z₄)).schedule.place i),
    Tame.read (y₄).val.val ((draw p d π E S hp hG hb K (Z₄)).schedule.place i)) = (b i).val
  rw [e,read_mark]
  rfl

theorem assignment_injective :
    Function.Injective (assignment p d π E S hp hG hb (X := X) K) := by
  intro u v h
  have e := total_eq p d π E S hp hG hb K u
  rw [h] at e
  exact Subtype.ext (Subtype.ext (Subtype.ext
    (e.symm.trans (total_eq p d π E S hp hG hb K v))))

def rectangle : ↥(D₂) ≃ Assignment p d π E S X K where
  toFun := assignment p d π E S hp hG hb K
  invFun := realization p d π E S hp hG hb K x ready
  left_inv _ := assignment_injective p d π E S hp hG hb K (restore p d π E S hp hG hb K x ready _)
  right_inv := restore p d π E S hp hG hb K x ready

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.redraw_matches
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.matching
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.restore
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.assignment_injective
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.rectangle
