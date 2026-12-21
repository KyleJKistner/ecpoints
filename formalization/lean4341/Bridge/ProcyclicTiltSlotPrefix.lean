import Bridge.ProcyclicTiltSlotRectangle
import Bridge.ProcyclicTiltSlotUniform

/-!
# Conditional uniformity on each original marked prefix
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

theorem given (y : ↥(D₂)) :
    y ∈ (Z₅) ↔ ∀ j : Fin K.m, j.val < i.val →
      π.comp ((F₃) j ((A₅) y j)) = (R₃).factor j := by
  rw [prefixCell,Tree.mem_slice]
  apply forall_congr'
  intro j
  change (_ → ((H₂).schedule y).factor j = _) ↔ _
  rw [part_eq p d π E S hp hG hb K y j]
  rfl

include ready in
theorem extend (a : ↥(U₅)) : ∃ y ∈ (Z₅), (A₅) y i = a := by
  let b := Function.update ((A₅) x) i a
  let y := (e₄).symm b
  have e : (A₅) y = b := (e₄).apply_symm_apply b
  refine ⟨y,(given p d π E S hp hG hb K x i y).mpr ?_,?_⟩
  · intro j h
    rw [e,show b j = (A₅) x j from Function.update_of_ne
      (show j ≠ i from (show j < i from h).ne) _ _]
    exact (part_eq p d π E S hp hG hb K x j).symm
  · rw [e]
    exact Function.update_self _ _ _

include ready in
/-- The history of earlier projected factors can be arbitrary. Future
choices are included in the conditional denominator. -/
theorem conditional (P : ↥(D₂) → Prop) (Q : Nat.Primes × G → Prop)
    (reads : ∀ y ∈ (Z₅), P y ↔ Q ((A₅) y i).val) :
    rate (Z₅) P = rate (U₅) Q := by
  let B := ∀ j : {j // j ≠ i}, (D₅) j
  let e : ↥(D₂) ≃ ↥(U₅) × B := (e₄).trans (Equiv.piSplitAt i (D₅))
  let T : B → Prop := fun y => ∀ j : Fin K.m, ∀ h : j.val < i.val,
    π.comp ((F₃) j (y ⟨j,(show j < i from h).ne⟩)) = (R₃).factor j
  exact uniform (Z₅) (U₅) e T (fun y => given p d π E S hp hG hb K x i y) P Q reads
    ⟨x,Tree.slice_self _ _ _⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.given
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.extend
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.conditional
