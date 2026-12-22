import Bridge.PowerReplacementRationalRay
import Bridge.PowerReplacementRationalEndpoint

/-!
# The actual radical field and the silent statistic depend only on a direction

The field identity holds over any prior field. Equality of the local test
at every element gives equality of the two prime counts and their exact
normalizing factors, including the trivial direction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

open ECPoints.Curve.Record

variable (p : Nat.Primes) (k : ℕ) (T : PrimeSet)
local notation "N₀" => p.val ^ (k+1)
local notation "R₀" => Reading p (k+1) T


variable {p k T} {u v : Nat.Primes → ℕ}

theorem same_field (h : index p k T u = index p k T v) (M : IntermediateField ℚ QB) :
    Mode.field p (k+1) T u M = Mode.field p (k+1) T v M := by
  have he : (Mode.field p (k+1) T u M).fixingSubgroup =
      (Mode.field p (k+1) T v M).fixingSubgroup := by
    ext g
    have e (a : Nat.Primes → ℕ) :
        g ∈ (Mode.field p (k+1) T a M).fixingSubgroup ↔
          g ∈ M.fixingSubgroup ∧ Mode.value p (k+1) T a g = 1 := by
      rw [Mode.field,fixing_root,Mode.value_eq,div_eq_iff (Mode.radical_ne p _ _ _),one_mul]
    rw [e,e,same_test h]
  rw [← InfiniteGalois.fixedField_fixingSubgroup (Mode.field p (k+1) T u M),he,
    InfiniteGalois.fixedField_fixingSubgroup]

theorem same_size (h : index p k T u = index p k T v) {n : ℕ} (hk : k ≤ n) :
    modeSize p k n T hk u = modeSize p k n T hk v := by
  unfold modeSize
  rw [← Subgroup.index_ker,← Subgroup.index_ker]
  apply congrArg Subgroup.index
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,Subtype.ext_iff,Subtype.ext_iff,
    Units.ext_iff,Units.ext_iff,Mode.character_eq,Mode.character_eq,
    Subgroup.coe_one,Units.val_one]
  exact same_test h _

theorem same_primes (h : index p k T u = index p k T v) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (S : PrimeSet) (n : ℕ) (t : ℝ) :
    modePrimes E p k S n T u 1 t = modePrimes E p k S n T v 1 t := by
  ext q
  simp only [modePrimes,Finset.mem_filter,pow_one,same_test h]

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.same_field
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.same_size
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.same_primes
