import Bridge.PowerCellAdaptive

/-!
# Conditioning with the observed set of positive-width primes

The second marked draw in the same cell has the uniform product law on
the actual compatible pairs. The width-zero components are exactly the
slots used by the one-step Frobenius count.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {I : Type}
  {S : PrimeSet} {X Y : ℝ} {p : Nat.Primes} {n : ℕ}


open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
open FrobeniusAverage
namespace Sites

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (B : PrimeSet) (move : ℕ → Prop)

variable (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a b : ↥(MarkedSpace G X))
local notation "m₀" => markedCoordinates p hp hG a
local notation "m₁" => markedCoordinates p hp hG b
local notation "x₀" => reduced T (m₀)
local notation "x₁" => reduced T (m₁)
local notation "B₀" => retained E p (x₀)

local notation "C₀" => code E p k ℓ (B₀) move
local notation "L₀" => label (C₀) X (x₀)

def options (i : ↥(occupied X (x₀))) :=
  intervalPairs G ({p} ∪ T) X i.val ((L₀) i)

abbrev tuple := ∀ i : ↥(occupied X (x₀)), ↥(options E p k ℓ move T hp hG a i)
abbrev fiber := {b : ↥(MarkedSpace G X) //
  record E p k ℓ move T hp hG b = record E p k ℓ move T hp hG a}

variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))

include ready in
def redrawEquiv : tuple E p k ℓ move T hp hG a ≃ fiber E p k ℓ move T hp hG a :=
  (productCell (C₀) T hp hG a (remembers E p k ℓ (B₀) move) ready).trans
    (Equiv.subtypeEquivRight fun b => (same_record E p k ℓ move T hp hG a b ready.simple).symm)

include ready in
theorem uniform (P : ↥(MarkedSpace G X) → Prop) :
    prob (fun b : fiber E p k ℓ move T hp hG a => P b.val) =
      prob (fun c => P ((redrawEquiv E p k ℓ move T hp hG a ready) c).val) :=
  (prob_equiv (redrawEquiv E p k ℓ move T hp hG a ready)
    (fun b : fiber E p k ℓ move T hp hG a => P b.val)).symm

variable (i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
local notation "q₀" => occupant X (x₀) i
local notation "g₀" => Split.value (x₀) (q₀)

def observed := ((q₀), (g₀))

theorem original_mem : observed p T hp hG a i ∈ options E p k ℓ move T hp hG a i := by
  obtain ⟨hs,hi⟩ := occupant_spec X (x₀) i
  exact mem_intervalPairs.mpr ⟨hi,Split.value_label (x₀) hs,rfl⟩

include ready in
theorem options_eq (active : move i.val) (silent : MarkedData.width E p (q₀) = 0) :
    options E p k ℓ move T hp hG a i =
    Marking.slot E p k ℓ (Subgroup.zpowers (g₀)) (B₀)
      (tameReading p k ℓ (B₀) (observed p T hp hG a i)) ({p} ∪ T)
      (Intervals.a X i.val) (Intervals.b X i.val) :=
  eligible E p k ℓ (B₀) move ready.large (occupied_subset X (x₀) i.property)
    active silent ((Split.value_ne_one_iff _ _).mpr (occupant_spec X (x₀) i).1)

theorem unique (fixed : ¬(move i.val ∧ MarkedData.width E p (q₀) = 0)) :
    options E p k ℓ move T hp hG a i = {observed p T hp hG a i} := by
  ext ⟨q,g⟩
  rw [Finset.mem_singleton]
  exact ⟨fun h => frozen E p k ℓ (B₀) move fixed (mem_intervalPairs.mp h).2.2,
    fun h => h.symm ▸ original_mem E p k ℓ move T hp hG a i⟩

end Sites
end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.Sites.redrawEquiv
#print axioms ECPoints.Exclusion.Pair.Sites.options_eq
#print axioms ECPoints.Exclusion.Pair.Sites.unique
