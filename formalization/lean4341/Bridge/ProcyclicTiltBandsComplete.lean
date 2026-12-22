import Bridge.ProcyclicTiltBandsEntries
import Bridge.ProcyclicTiltBandsFrame

/-!
# Coordinatewise completion using one chart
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
local notation "d₀" => entryAt (X := X) p T hp hG

variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))
local notation "e₀" => redrawEquiv (X := X) E p k ℓ move T hp hG a ready

open Selmer.Exposure

theorem entry_fiber_empty (z : F₀) {i : ℕ} (hi : i ∉ (I₀)) :
    (d₀) z.val i = none := by
  apply entry_empty
  rwa [same_occupied E p k ℓ move T hp hG a z.val z.property]

include ready

/-- The product chart realizes the masked draw on its entire domain,
with the same physical interval mask on any two representatives. -/
theorem entry_pick (mask : ℕ → Bool) (x y : O₀) :
    (d₀) ((e₀) (pick (fun i => mask i.val) x y)).val =
      pick mask ((d₀) ((e₀) x).val) ((d₀) ((e₀) y).val) := by
  funext i
  by_cases hi : i ∈ (I₀)
  · let u : ↥(I₀) := ⟨i,hi⟩
    change (d₀) ((e₀) (pick (fun i => mask i.val) x y)).val u.val =
      if mask u.val then (d₀) ((e₀) y).val u.val else (d₀) ((e₀) x).val u.val
    rw [entry_redraw,entry_redraw,entry_redraw]
    cases h : mask u.val <;> simp [pick,h]
  · change _ = if mask i then (d₀) ((e₀) y).val i else (d₀) ((e₀) x).val i
    rw [entry_fiber_empty E p k ℓ move T hp hG a _ hi,
      entry_fiber_empty E p k ℓ move T hp hG a _ hi,
      entry_fiber_empty E p k ℓ move T hp hG a _ hi,ite_self]

theorem entry_complete (mask : ℕ → Bool) (x y : ↥(MarkedSpace G X))
    (hx : record E p k ℓ move T hp hG x = (r₀))
    (hy : record E p k ℓ move T hp hG y = (r₀)) :
    ∃ z, record E p k ℓ move T hp hG z = (r₀) ∧
      (d₀) z = pick mask ((d₀) x) ((d₀) y) := by
  let c := (e₀).symm ⟨x,hx⟩
  let d := (e₀).symm ⟨y,hy⟩
  let u := (e₀) (pick (fun i => mask i.val) c d)
  refine ⟨u.val,u.property,?_⟩
  have h := entry_pick E p k ℓ move T hp hG a ready mask c d
  have e : ((e₀) c).val = x := congrArg Subtype.val ((e₀).apply_symm_apply ⟨x,hx⟩)
  have e' : ((e₀) d).val = y := congrArg Subtype.val ((e₀).apply_symm_apply ⟨y,hy⟩)
  rw [e,e'] at h
  exact h

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.entry_pick
#print axioms ECPoints.Exclusion.Pair.Sites.entry_complete
