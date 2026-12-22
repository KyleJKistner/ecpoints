import Bridge.ProcyclicTiltBandsChoices

/-!
# Read compatible pairs directly from the common archive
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

/-- A finset of physical alternatives in any occupied interval depends
only on the record. No second budget inequality is used here. -/
def archiveOptions (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)
    (X : ℝ) (r : Snapshot G p k n T) (i : ℕ) : Finset (Nat.Primes × G) :=
  intervalPairs G ({p} ∪ T) X i (fun q g => some (code E p k ℓ r.1 move i q g) = saved r i)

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

theorem from_archive (i : ↥(I₀)) :
    options E p k ℓ move T hp hG a i = archiveOptions E p k ℓ move X (r₀) i.val := by
  unfold archiveOptions
  rw [saved_record E p k ℓ move T hp hG a i]
  apply congrArg (intervalPairs G ({p} ∪ T) X i.val)
  funext q g
  exact propext ⟨fun h => congrArg some h,fun h => Option.some.inj h⟩

theorem same_options (same : (r₁) = (r₀))
    (i : ↥(I₀)) (j : ↥(I₁)) (e : j.val = i.val) :
    options E p k ℓ move T hp hG b j = options E p k ℓ move T hp hG a i := by
  rw [from_archive,from_archive,same,e]

theorem same_slots (same : (r₁) = (r₀)) (m : ℕ)
    (h : m ≤ (B₀).card) (h' : m ≤ (B₁).card) (i : Fin m) :
    options E p k ℓ move T hp hG b (slots E p k ℓ move T hp hG b C m h' i) =
      options E p k ℓ move T hp hG a (slots E p k ℓ move T hp hG a C m h i) :=
  same_options E p k ℓ move T hp hG a b same _ _
    (slots_eq E p k ℓ move T hp hG a b C m same h h' i)

theorem alternative (same : (r₁) = (r₀)) (m : ℕ)
    (h : m ≤ (B₀).card) (h' : m ≤ (B₁).card) (i : Fin m) :
    observed p T hp hG b (slots E p k ℓ move T hp hG b C m h' i) ∈
      options E p k ℓ move T hp hG a (slots E p k ℓ move T hp hG a C m h i) := by
  rw [← same_slots E p k ℓ move T hp hG a b C same m h h' i]
  exact original_mem E p k ℓ move T hp hG b _

theorem same_occupied (same : (r₁) = (r₀)) : (I₁) = (I₀) :=
  congrArg domain same

theorem record_simple (same : (r₁) = (r₀)) (ready : noCollision X (x₀)) :
    noCollision X (x₁) :=
  (congrArg (fun r => r.2.2.2.2.2.1) same).mpr ready

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.from_archive
#print axioms ECPoints.Exclusion.Pair.Sites.same_options
#print axioms ECPoints.Exclusion.Pair.Sites.same_slots
#print axioms ECPoints.Exclusion.Pair.Sites.alternative
#print axioms ECPoints.Exclusion.Pair.Sites.same_occupied
#print axioms ECPoints.Exclusion.Pair.Sites.record_simple
