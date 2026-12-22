import Bridge.ProcyclicTiltBandsPool

/-!
# The archived interval count equals the actual selected prime count
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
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
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 180000

variable {G : Type} [CommGroup G] [Fintype G]
  {T : PrimeSet} {X : ℝ} {p : Nat.Primes} {k n : ℕ}

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a b : ↥(MarkedSpace G X)) (C : Subgroup G)
local notation "r₀" => record E p k ℓ move T hp hG a
local notation "r₁" => record E p k ℓ move T hp hG b
local notation "x₀" => reduced T (markedCoordinates p hp hG a)
local notation "x₁" => reduced T (markedCoordinates p hp hG b)
local notation "I₀" => occupied X (x₀)
local notation "I₁" => occupied X (x₁)
local notation "B₀" => bands C (r₀)
local notation "B₁" => bands C (r₁)

def asOccupied (j : ↥(B₀)) : ↥(I₀) :=
  ⟨j.val,bands_subset C (r₀) j.property⟩

def bandPrime (j : ↥(B₀)) : Subtype (pivotAt E p T C X a.val) :=
  ⟨occupant X (x₀) (asOccupied E p k ℓ move T hp hG a C j),
    occupant_pivot E p T hp hG a _ ((mem_bands E p k ℓ move T hp hG a C
      (asOccupied E p k ℓ move T hp hG a C j)).mp j.property)⟩

variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))
    (hC : C ∈ cyclicSubgroups G)

include ready hC in
theorem bandPrime_bijective : Function.Bijective (bandPrime E p k ℓ move T hp hG a C) := by
  constructor
  · intro i j e
    have e' : asOccupied E p k ℓ move T hp hG a C i =
        asOccupied E p k ℓ move T hp hG a C j :=
      Box.occupant_injective X (x₀) ready.large (congrArg (fun u :
        Subtype (pivotAt E p T C X a.val) => u.val) e)
    exact Subtype.ext (congrArg (fun u : ↥(I₀) => u.val) e')
  rintro ⟨q,hq⟩
  obtain ⟨i,e,h⟩ := pivot_occupant E p T hp hG hC a ready hq
  exact ⟨⟨i.val,(mem_bands E p k ℓ move T hp hG a C i).mpr h⟩, Subtype.ext e⟩

include ready hC in
theorem bands_card :
    ((B₀).card : ℝ) = chosenNumber E p T C 0 X a.val := by
  have e := Nat.card_congr (Equiv.ofBijective _
    (bandPrime_bijective E p k ℓ move T hp hG a C ready hC))
  rw [Nat.card_eq_fintype_card (α := ↥(B₀)),Fintype.card_coe] at e
  exact congrArg (Nat.cast (R := ℝ)) e

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.bandPrime_bijective
#print axioms ECPoints.Exclusion.Pair.Sites.bands_card
