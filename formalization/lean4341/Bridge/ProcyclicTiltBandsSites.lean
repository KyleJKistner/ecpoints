import Bridge.ProcyclicTiltBandsOrder

/-!
# The common numbering in the true occupied types of two draws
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

variable (m : ℕ)

abbrev slots (h : m ≤ (B₀).card) : Fin m ↪ ↥(I₀) := positions C (r₀) m h

theorem slots_pivot (h : m ≤ (B₀).card) (i : Fin m) :
    PivotSite E p C X (x₀) (slots E p k ℓ move T hp hG a C m h i) :=
  (mem_bands E p k ℓ move T hp hG a C _).mp (numbers_mem C (r₀) m h i)

theorem slot_inertia (full : C.map ℓ = ⊤) (h : m ≤ (B₀).card) (i : Fin m) :
    ECPoints.PowerLocal.inertiaImage p k (ℓ.comp a.val.val)
      (occupant X (x₀) (slots E p k ℓ move T hp hG a C m h i)) = ⊤ := by
  have pv := slots_pivot E p k ℓ move T hp hG a C m h i
  exact PowerLocal.Pivot.full p k ℓ (occupant_pivot E p T hp hG a _ pv).2.2 full

theorem slots_indices (h : m ≤ (B₀).card) (i : Fin m) :
    (slots E p k ℓ move T hp hG a C m h i).val ∈ Intervals.indices X :=
  occupied_subset X (x₀) (slots E p k ℓ move T hp hG a C m h i).property

theorem slots_primes_injective (large : 1 < X) (h : m ≤ (B₀).card) :
    Function.Injective (fun i => occupant X (x₀) (slots E p k ℓ move T hp hG a C m h i)) :=
  (Box.occupant_injective X (x₀) large).comp (slots E p k ℓ move T hp hG a C m h).injective

theorem enough_eq (same : (r₁) = (r₀)) (h : m ≤ (B₀).card) : m ≤ (B₁).card :=
  (congrArg (fun r => m ≤ (bands C r).card) same).mpr h

theorem slots_eq (same : (r₁) = (r₀)) (h : m ≤ (B₀).card) (h' : m ≤ (B₁).card)
    (i : Fin m) :
    (slots E p k ℓ move T hp hG b C m h' i).val =
      (slots E p k ℓ move T hp hG a C m h i).val :=
  positions_eq C (r₀) (r₁) m same h h' i

theorem slots_mask (other : ℕ → Prop)
    (h : m ≤ (B₀).card) (h' : m ≤ (bands C (record E p k ℓ other T hp hG a)).card) :
    slots E p k ℓ move T hp hG a C m h = slots E p k ℓ other T hp hG a C m h' := by
  ext i
  exact DFunLike.congr_fun (numbers_congr C (r₀) _ m h h'
    (mask_independent E p k ℓ move T hp hG a C other)) i

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.slots_pivot
#print axioms ECPoints.Exclusion.Pair.Sites.slot_inertia
#print axioms ECPoints.Exclusion.Pair.Sites.slots_indices
#print axioms ECPoints.Exclusion.Pair.Sites.slots_primes_injective
#print axioms ECPoints.Exclusion.Pair.Sites.enough_eq
#print axioms ECPoints.Exclusion.Pair.Sites.slots_eq
#print axioms ECPoints.Exclusion.Pair.Sites.slots_mask
