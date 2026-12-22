import Bridge.ProcyclicTiltBandsChart
import Bridge.CommonHistoryAdaptiveMark

/-!
# The global archive swap specializes to the actual adaptive row map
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
    (C : Subgroup G) (m l r : ℕ) (bits : TrialSlots m l r → Bool)
    (a : ↥(MarkedSpace G X))


/-- The first marginal map on each usable left row is the actual
marked specialization used in the common-history trial argument. -/
theorem bandSwap_row
    (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))
    (h : ((m - 1) * l * r) + 1 ≤ (bands C (record (X := X) E p k ℓ move T hp hG a)).card)
    (x : tuple E p k ℓ move T hp hG a) :
    (bandSwap (X := X) E p k ℓ move T hp hG C ((m - 1) * l * r) bits
      (a,((redrawEquiv (X := X) E p k ℓ move T hp hG a ready) x).val)).1 =
      rowMark (X := X) (m := m) (l := l) (r := r) E p k ℓ move T hp hG a
        (used C (record E p k ℓ move T hp hG a) ((m - 1) * l * r) h) ready x bits := by
  have he := bandSwap_left E p k ℓ move T hp hG C ((m - 1) * l * r) bits a ready h
    (rowOrigin E p k ℓ move T hp hG a) x
  rw [rowMark_origin E p k ℓ move T hp hG a ready] at he
  exact he

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.bandSwap_row
