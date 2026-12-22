import Bridge.ProcyclicTiltBandsAll
import Bridge.HaarFiniteMask

/-!
# The trial mask is fixed by the archive and leaves the spare untouched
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


variable (C : Subgroup G) (N : ℕ) (bits : Fin N → Bool)

/-- A mask on physical interval numbers. Missing bands, a missing spare
interval, and numbers outside the occupied set all give false. -/
def bandMask (r : Snapshot G p k n T) (i : ℕ) : Bool :=
  if h : N+1 ≤ (bands C r).card then
    if hi : i ∈ domain r then extendBits (used C r N h) bits ⟨i,hi⟩ else false
  else false

theorem bandMask_on (r : Snapshot G p k n T) (h : N+1 ≤ (bands C r).card)
    (i : ↥(domain r)) :
    bandMask C N bits r i.val = extendBits (used C r N h) bits i := by
  rw [bandMask,dite_eq_left h,dite_eq_left i.property]

theorem bandMask_used (r : Snapshot G p k n T) (h : N+1 ≤ (bands C r).card)
    (j : Fin N) : bandMask C N bits r (used C r N h j).val = bits j := by
  rw [bandMask_on C N bits r h,extendBits_apply]

theorem bandMask_spare (r : Snapshot G p k n T) (h : N+1 ≤ (bands C r).card) :
    bandMask C N bits r (spare C r N h).val = false := by
  rw [bandMask_on C N bits r h]
  exact extendBits_unused _ _ _ (spare_outside C r N h)

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.bandMask_on
#print axioms ECPoints.Exclusion.Pair.Sites.bandMask_used
#print axioms ECPoints.Exclusion.Pair.Sites.bandMask_spare
