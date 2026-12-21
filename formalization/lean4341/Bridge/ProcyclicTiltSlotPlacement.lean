import Bridge.ProcyclicTiltSlotMark

/-!
# An arbitrary tuple of replacements recovers its exact slot factors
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

def placement : Tilt.Record.Slots p K.m where
  prime i := (b i).val.1
  distinct := injective p d π E S hp hG hb K x ready b
  away i h := (V₀ i (b i)).2.1 (mem_union_left _ (mem_singleton.mpr h))
local notation "y₄" => redraw p d π E S hp hG hb K x ready b
local notation "L₄" => placement p d π E S hp hG hb K x ready b

omit [Fintype ↥(MarkedSpace G X)] [Fintype G] in
theorem same_factor {q : Nat.Primes} {s t : G} (h : s = t)
    {hs : orderOf s ∣ q.val-1} {ht : orderOf t ∣ q.val-1} :
    (D₀).factor q s hs = (D₀).factor q t ht := by
  subst t
  rfl

theorem read_mark (i : Fin K.m) :
    Tame.read (y₄).val.val ((L₄).prime i) = (b i).val.2 :=
  read_assembled p d π E S hp hG hb K x ready b i

theorem mark_part (i : Fin K.m) :
    (L₄).part hG (y₄).val i = (F₃) i (b i) :=
  same_factor (read_mark p d π E S hp hG hb K x ready b i)

theorem mark_seed :
    (L₄).base hG (y₄).val = K.seed := by
  have e : ∏ i, (L₄).part hG (y₄).val i = ∏ i, (F₃) i (b i) :=
    prod_congr rfl fun i _ => mark_part p d π E S hp hG hb K x ready b i
  rw [Tilt.Record.Slots.base,e]
  exact mul_div_cancel_right K.seed _

theorem mark_subgroup (i : Fin K.m) :
    inertiaType (y₄).val ((L₄).prime i) = K.C i := by
  rw [image_read p hG _ _ ((L₄).away i),read_mark]
  exact (V₀ i (b i)).2.2.2.2.2.1

theorem mark_weight (i : Fin K.m) :
    (L₄).power (y₄).val d π i = (R₃).degree i := by
  rw [Tilt.Record.Slots.power,mark_subgroup]
  exact (position_level p d π E S hp hG x.val (W₀) i).symm

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.placement
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.mark_part
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.mark_seed
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.mark_subgroup
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.mark_weight
