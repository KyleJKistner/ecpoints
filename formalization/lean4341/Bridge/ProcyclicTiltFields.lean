import Bridge.ProcyclicTiltSlots
import Bridge.ProcyclicTiltAllMarked

/-!
# Both bounds for every eligible row of one good original mark

The sufficient debit is the number of selected active width-one primes
omitted from the ordered list. No condition on the disposition of their
types is imposed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

open ECPoints.Conductor ECPoints.Statement ECPoints.Global.NorthBridge
open ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North Module
attribute [local instance] isGalois_fixedField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet) (T : Set Nat.Primes)
   (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open Harmonic

variable (a : Margin.Mark G) (l : List Nat.Primes)
   (F : Margin.Mark G → ℝ) (c : ℕ)
local notation "φ₀" => Subtype.val (Sigma.snd a)
local notation "J₀" => l.map (inertiaType (φ₀))
local notation "I₀" => exterior p d π E S T (φ₀) hp
variable {L : Type} [Fintype L]
   (e : L ≃ (↥(exterior p d π E S T a.2.val hp) → Sampling.Cyclic p (d+1)))

theorem target_nontrivial : Nontrivial (Sampling.Cyclic p (d+1)) := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [← Nat.card_eq_fintype_card,Sampling.cyclic_card]
  exact one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero d)

def debitCount :=
  (∑ D ∈ Margin.active π, chosenNumber E p S D 1 a.1 (φ₀)) - (l.length : ℝ)

local notation "W₀" => fieldRow p d π E S T hp hG (φ₀) e c (J₀)

/-- This can be applied at any reindexing or translation of the readouts
and any order of the marked primes. -/
theorem field_bounds (sur : Function.Surjective π)
    (event : 0 < Margin.markedScale a ∧ narrowEvent E p S π F a)
    (slots : Slots p d π E S T (φ₀) a.1 l)
    (loss : debitCount p d π E S a l ≤ F a)
    (fixed : c₃ E p + S.card * 2 ≤ c) (charge : (c : ℝ) ≤ F a)
    (x : L) (read : ∀ q : ↥(I₀), e x q = π ((φ₀).val (Global.NorthBridge.Frob q.val))) :
    (W₀).load ≤ (W₀).credit ∧
    base^finrank (ZMod p) (stage E p d (π.comp (φ₀).val) T) ≤ (W₀).cost x := by
  let _ : Nontrivial (Sampling.Cyclic p (d+1)) := target_nontrivial p d
  refine ⟨?_,field_cost p d π E S T hp hG (φ₀) e c (J₀) x read fixed⟩
  have hd : ∑ D ∈ Margin.active π, (chosenNumber E p S D 1 a.1 (φ₀) -
      ((J₀).count D : ℝ)) ≤ F a := by
    rw [slot_loss p d π E S T (φ₀) a.1 l slots]
    exact loss
  exact (priced p d π e (fun q => inertiaType (φ₀) q.val)
    (exterior_active p d π E S T hp hG (φ₀))
    (fun q => MarkedData.width E p q.val) (fun _ => width_le_two E p _)
    c (J₀) (u := fun D => fullNumber E p S D 1 (φ₀))
    (v := fun D => fullNumber E p S D 2 (φ₀))
    (s := fun D => chosenNumber E p S D 1 a.1 (φ₀))
    event.2 (Margin.alpha_pos π p sur) event.1 charge
    (slot_active p d π E S T (φ₀) a.1 l slots)
    (fun _ => slot_le p d π E S T (φ₀) a.1 l slots) hd
    (fun _ => exterior_slot_le p d π E S T hp (φ₀) a.1 l slots)
    (fun _ => exterior_le p d π E S T hp (φ₀) 2)).2.1

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.target_nontrivial
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.field_bounds
