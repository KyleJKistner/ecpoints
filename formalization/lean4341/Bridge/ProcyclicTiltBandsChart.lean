import Bridge.ProcyclicTiltBandsSwap

/-!
# Exchange in every chart, including ones different from the witness
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxErrors 3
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
    (C : Subgroup G) (N : ℕ) (bits : Fin N → Bool)
    (a : ↥(MarkedSpace G X))

local notation "r₀" => record (X := X) E p k ℓ move T hp hG a
local notation "a₀" => reduced T (markedCoordinates p hp hG a)
local notation "I₀" => occupied X (a₀)
local notation "O₀" => tuple E p k ℓ move T hp hG a
local notation "F₀" => fiber E p k ℓ move T hp hG a
local notation "d₀" => entryAt (X := X) p T hp hG

variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))
local notation "e₀" => redrawEquiv (X := X) E p k ℓ move T hp hG a ready

variable (h : N + 1 ≤ (bands C (record (X := X) E p k ℓ move T hp hG a)).card)
local notation "u₀" => used C (r₀) N h
local notation "P₀" => bandFrame (X := X) E p k ℓ move T hp hG C N bits
local notation "W₀" => bandSwap (X := X) E p k ℓ move T hp hG C N bits

open Selmer.Exposure

/-- Within a cell, the global permutation agrees with the exchange of
arbitrary tuples in the chart of any ready draw in that cell. -/
theorem bandSwap_left (x y : O₀) :
    ((W₀) (((e₀) x).val,((e₀) y).val)).1 =
      ((e₀) (pick (extendBits (u₀) bits) x y)).val := by
  let xc := (e₀) x
  let yc := (e₀) y
  let w := (e₀) (pick (extendBits (u₀) bits) x y)
  have h₁ : (P₀).enabled xc.val yc.val :=
    ⟨yc.property.trans xc.property.symm,a,xc.property.symm,ready,h⟩
  apply h₁.eq_mix (z := w.val) (w.property.trans xc.property.symm)
  change (d₀) w.val = pick (bandMask C N bits (record E p k ℓ move T hp hG xc.val))
    ((d₀) xc.val) ((d₀) yc.val)
  rw [xc.property]
  have ht : (fun i : ↥(I₀) => bandMask C N bits (r₀) i.val) =
      extendBits (u₀) bits :=
    funext (bandMask_on C N bits (r₀) h)
  have eq := entry_pick E p k ℓ move T hp hG a ready (bandMask C N bits (r₀)) x y
  rw [ht] at eq
  exact eq

theorem bandSwap_chart (x y : O₀) :
    (W₀) (((e₀) x).val,((e₀) y).val) =
      (((e₀) (pick (extendBits (u₀) bits) x y)).val,
        ((e₀) (pick (extendBits (u₀) bits) y x)).val) :=
  Prod.ext (bandSwap_left E p k ℓ move T hp hG C N bits a ready h x y)
    (bandSwap_left E p k ℓ move T hp hG C N bits a ready h y x)

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.bandSwap_left
#print axioms ECPoints.Exclusion.Pair.Sites.bandSwap_chart
