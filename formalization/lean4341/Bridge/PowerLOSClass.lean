import Bridge.PowerLOSDegree
import Bridge.ProcyclicPrimeClass
import Bridge.ProcyclicPrimeGap
import Bridge.PowerReplacementSparseFamily

/-!
# The two external analytic inputs over the rationals

The following data package the consequences of Lemke Oliver and Smith,
arXiv:2405.08383, Theorems 1.9 and 6.7, needed at one fixed degree bound.
The analytic theorems themselves remain hypotheses. The constants have
been weakened uniformly over the finitely many possible degrees.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
namespace ECPoints.Exclusion
open Selmer.Support Module NumberField Filter
open ECPoints.Conductor ECPoints.PowerLocal
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open scoped Topology Classical

/-- The fixed-degree sparsity estimate and single-class Chebotarev estimate
use the same predicate on Galois subfields. An exceptional subfield is
quadratic, with a root strictly below one. -/
structure RationalLaw (D : ℕ) where
  bad : IntermediateField ℚ QB → Prop
  exceptional : IntermediateField ℚ QB → Prop
  beta : IntermediateField ℚ QB → ℝ
  sparse : Sparse.LOS D (Sparse.epsilon D) bad
  quad : ∀ J, exceptional J → finrank ℚ J = 2
  lt : ∀ J, exceptional J → beta J < 1
  A : ℕ
  C : ℝ
  c : ℝ
  H : ℝ
  C_pos : 0 < C
  c_pos : 0 < c
  count : ∀ L : IntermediateField ℚ QB, ∀ [NumberField L] [IsGalois ℚ L],
    finrank ℚ L ≤ D → ∀ t : ℝ, H ≤ t →
    (Real.log (3 * (discr L).natAbs)) ^ A < t →
    (∀ J : IntermediateField ℚ QB, ∀ [NumberField J] [IsGalois ℚ J], J ≤ L → bad J →
      C * Real.log (3 * (discr J).natAbs) ^ 2 ≤ Real.log t ∧
      (exceptional J → 1 / (40 * Real.sqrt (Real.log t)) ≤ 1 - beta J)) →
    ∀ z : ConjClasses (Gal(L/ℚ)), PrimeError L (fun x => ConjClasses.mk x = z) t
      (t * Real.exp (-c * Real.sqrt (Real.log t)))

namespace RationalLaw
variable {D : ℕ} (W : RationalLaw D) (S : Finset Nat.Primes) (hD : 2 ≤ D)

def family := Sparse.family D S W.bad hD W.sparse

def error (t : ℝ) := (D : ℝ) * (t * Real.exp (-W.c * Real.sqrt (Real.log t)))

def supportBound (D : ℕ) (S : Finset Nat.Primes) : ℕ :=
  (D.factorial * ∏ q ∈ S, q.val)^D

theorem supportBound_pos : 0 < supportBound D S :=
  pow_pos (Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun q _ => q.property.pos)) _

end RationalLaw
end ECPoints.Exclusion
#print axioms ECPoints.Exclusion.RationalLaw.supportBound_pos
