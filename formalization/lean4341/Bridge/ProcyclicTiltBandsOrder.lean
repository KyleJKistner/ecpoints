import Bridge.ProcyclicTiltBandsPool
import Mathlib.Data.Finset.Sort

/-!
# Canonical increasing interval numbering with a spare position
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

variable (C : Subgroup G) (r s : Snapshot G p k n T) (m : ℕ)

def firstBands (u : Finset ℕ) (m : ℕ) (h : m ≤ u.card) : Fin m ↪o ℕ :=
  (Fin.castLEOrderEmb h).trans (u.orderEmbOfFin rfl)

def numbers (h : m ≤ (bands C r).card) : Fin m ↪o ℕ :=
  firstBands (bands C r) m h

theorem numbers_mem (h : m ≤ (bands C r).card) (i : Fin m) :
    numbers C r m h i ∈ bands C r :=
  Finset.orderEmbOfFin_mem _ rfl (i.castLE h)

theorem numbers_congr (h : m ≤ (bands C r).card) (h' : m ≤ (bands C s).card)
    (he : bands C r = bands C s) :
    numbers C r m h = numbers C s m h' := by
  unfold numbers
  congr

/-- Positions indexed in the exact occupied type used by the product cell. -/
def positions (h : m ≤ (bands C r).card) : Fin m ↪ ↥(domain r) where
  toFun i := ⟨numbers C r m h i,bands_subset C r (numbers_mem C r m h i)⟩
  inj' _ _ e := (numbers C r m h).injective (congrArg (fun u : ↥(domain r) => u.val) e)

theorem positions_val (h : m ≤ (bands C r).card) (i : Fin m) :
    (positions C r m h i).val = numbers C r m h i := rfl

theorem positions_eq (he : s = r)
    (h : m ≤ (bands C r).card) (h' : m ≤ (bands C s).card) (i : Fin m) :
    (positions C s m h' i).val = (positions C r m h i).val := by
  subst s
  rfl

def used (h : m+1 ≤ (bands C r).card) : Fin m ↪ ↥(domain r) :=
  Fin.castSuccEmb.trans (positions C r (m+1) h)

def spare (h : m+1 ≤ (bands C r).card) : ↥(domain r) :=
  positions C r (m+1) h (Fin.last m)

theorem used_lt_spare (h : m+1 ≤ (bands C r).card) (i : Fin m) :
    (used C r m h i).val < (spare C r m h).val :=
  (numbers C r (m+1) h).strictMono (Fin.castSucc_lt_last i)

theorem spare_distinct (h : m+1 ≤ (bands C r).card) (i : Fin m) :
    used C r m h i ≠ spare C r m h :=
  fun e => (used_lt_spare C r m h i).ne (congrArg Subtype.val e)

theorem spare_outside (h : m+1 ≤ (bands C r).card) :
    spare C r m h ∉ Set.range (used C r m h) := by
  rintro ⟨i,hi⟩
  exact spare_distinct C r m h i hi

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.numbers_mem
#print axioms ECPoints.Exclusion.Pair.Sites.numbers_congr
#print axioms ECPoints.Exclusion.Pair.Sites.positions_eq
#print axioms ECPoints.Exclusion.Pair.Sites.used_lt_spare
#print axioms ECPoints.Exclusion.Pair.Sites.spare_distinct
#print axioms ECPoints.Exclusion.Pair.Sites.spare_outside
