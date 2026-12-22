import Bridge.ProcyclicTiltBandsArchive
import Bridge.PowerCellPrefix

/-!
# Recover every interval pair on an arbitrary member of a witnessed cell
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxErrors 2
set_option maxRecDepth 8500

namespace ECPoints.Exclusion.Pair.Sites
open Filter Finset
open scoped Topology Classical


open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
set_option synthInstance.maxHeartbeats 180000

variable {G : Type} [CommGroup G] [Fintype G]
  {T : PrimeSet} {X : ℝ} {p : Nat.Primes} {k n : ℕ}

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a b : ↥(MarkedSpace G X))

local notation "r₀" => record E p k ℓ move T hp hG a
local notation "a₀" => reduced T (markedCoordinates p hp hG a)
local notation "I₀" => occupied X (a₀)
local notation "O₀" => tuple E p k ℓ move T hp hG a
local notation "F₀" => fiber E p k ℓ move T hp hG a

/-- The pair at a physical interval, with none at unoccupied numbers. -/
def entryAt (i : ℕ) : Option (Nat.Primes × G) :=
  if hi : i ∈ (I₀) then some (observed p T hp hG a ⟨i,hi⟩) else none

theorem entry_occupied (i : ↥(I₀)) :
    entryAt p T hp hG a i.val = some (observed p T hp hG a i) :=
  dite_eq_left i.property

theorem entry_empty {i : ℕ} (hi : i ∉ (I₀)) : entryAt p T hp hG a i = none :=
  dite_eq_right hi

local notation "d₀" => entryAt (X := X) p T hp hG
variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))
local notation "e₀" => redrawEquiv (X := X) E p k ℓ move T hp hG a ready

include ready

theorem entry_redraw (c : O₀) (i : ↥(I₀)) :
    (d₀) ((e₀) c).val i.val = some (c i).val := by
  let z := (e₀) c
  let y := reduced T (markedCoordinates p hp hG z.val)
  have h : occupied X y = (I₀) :=
    same_occupied E p k ℓ move T hp hG a z.val z.property
  let j : ↥(occupied X y) := ⟨i.val,h.symm ▸ i.property⟩
  have hn : noCollision X y :=
    record_simple E p k ℓ move T hp hG a z.val z.property ready.simple
  obtain ⟨hs,hg⟩ := read_redraw E p k ℓ move T hp hG a ready i c
  have he : occupant X y j = (c i).val.1 :=
    occupant_eq X y hn j hs (mem_intervalPairs.mp (c i).property).1
  refine (entry_occupied p T hp hG z.val j).trans (congrArg some ?_)
  change (occupant X y j,Split.value y (occupant X y j)) = (c i).val
  rw [he]
  exact Prod.ext rfl hg

theorem entry_decode (z : F₀) (i : ↥(I₀)) :
    (d₀) z.val i.val = some ((e₀).symm z i).val := by
  have h := entry_redraw E p k ℓ move T hp hG a ready ((e₀).symm z) i
  rwa [Equiv.apply_symm_apply] at h

/-- Reading all the occupied pairs separates the entire cell. -/
theorem entry_injective (x y : F₀) (he : (d₀) x.val = (d₀) y.val) : x = y := by
  apply (e₀).symm.injective
  funext i
  apply Subtype.ext
  apply Option.some.inj
  rw [← entry_decode E p k ℓ move T hp hG a ready x i,
    ← entry_decode E p k ℓ move T hp hG a ready y i,he]

theorem entry_separate (x y : ↥(MarkedSpace G X))
    (hx : record E p k ℓ move T hp hG x = (r₀))
    (hy : record E p k ℓ move T hp hG y = (r₀))
    (he : (d₀) x = (d₀) y) : x = y :=
  congrArg Subtype.val (entry_injective E p k ℓ move T hp hG a ready ⟨x,hx⟩ ⟨y,hy⟩ he)

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.entry_redraw
#print axioms ECPoints.Exclusion.Pair.Sites.entry_decode
#print axioms ECPoints.Exclusion.Pair.Sites.entry_injective
#print axioms ECPoints.Exclusion.Pair.Sites.entry_separate
