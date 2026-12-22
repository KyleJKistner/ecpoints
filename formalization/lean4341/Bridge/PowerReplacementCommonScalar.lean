import Bridge.CommonHistoryIdealLaw

/-!
# An ordinary prime-ideal input for all the rational events

Every prime sum in this file counts ordinary prime ideals of some
number field by absolute norm.  The exceptional family is defined
using bounded signed differences over proper normal subextensions.
The usual effective theorem is allowed a real-zero term.  None of
these analytic inputs is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals.Scalar
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open ECPoints.Conductor.HaarFinite ECPoints.Exclusion.Sparse
local notation "Fld" => IntermediateField ℚ QB

def delta (K : Fld) [NumberField K] (t : ℝ) : ℝ :=
  ((primeIdeals K t).card : ℝ) - primeMass t

def height (K : Fld) [NumberField K] : ℝ := Real.log (3 * (discr K).natAbs)

variable {K J : Fld} [NumberField K] [NumberField J]

theorem height_pos (K : Fld) [NumberField K] : 0 < height K := by
  have hd : 1 ≤ ((discr K).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
  exact Real.log_pos (by linarith)

omit [NumberField K] in
theorem degree_le (h : K ≤ J) : finrank ℚ K ≤ finrank ℚ J :=
  LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion h).toLinearMap)
    (IntermediateField.inclusion h).injective

theorem height_le (h : K ≤ J) : height K ≤ height J := by
  let _ := (IntermediateField.inclusion h).toAlgebra
  have habs : (discr K).natAbs ≤ (discr J).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero J))
      (Int.natAbs_dvd_natAbs.mpr (discr_dvd_discr K J))
  have hpos : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  exact Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr habs) (by norm_num))

/-- A signed count from a subfield of a strictly smaller normal field. -/
structure Lower (L : Fld) [NumberField L] where
  J : Fld
  [number : NumberField J]
  [normal : IsGalois ℚ J]
  below : J ≤ L
  smaller : finrank ℚ J < finrank ℚ L
  K : Fld
  [finite : NumberField K]
  sub : K ≤ J
  sign : ℝ
  unit : |sign| ≤ 1

attribute [instance] Lower.number Lower.normal Lower.finite

/-- A field-by-field criterion.  The lower fields and coefficients must
work at once for every admissible real endpoint, including nonintegers. -/
def ordinary (A B : ℕ) (c H M : ℝ) (L : Fld) : Prop :=
  ∀ [NumberField L] [IsGalois ℚ L], ∀ K : Fld, ∀ [NumberField K], K ≤ L →
  ∃ n ≤ B, ∃ s : Fin n → Lower L, ∀ t : ℝ, H ≤ t → height L ^ A < t →
    |delta K t - ∑ i, (s i).sign * delta (s i).K t| ≤ M * rate c t

/-- The bounded-degree single-field theorem permits one real-zero term.
The input `inherit` abstracts the close-zero consequence of Stark's
quadratic descent for a possibly nonnormal field. -/
structure Input (D : ℕ) where
  A : ℕ
  B : ℕ
  H : ℝ
  M : ℝ
  C : ℝ
  c : ℝ
  b : ℝ
  large : 1 < H
  factor : 0 ≤ M
  pos : 0 < c
  small : c ≤ 1 / 40
  b_pos : 0 < b
  enough : b ^ 2 ≤ C
  exceptional : Fld → Prop
  beta : Fld → ℝ
  quad : ∀ J, exceptional J → finrank ℚ J = 2
  lt : ∀ J, exceptional J → beta J < 1
  sparse : Sparse.LOS D (Sparse.epsilon D)
    (fun J => ¬ ordinary A B c H M J ∨ exceptional J)
  zero : Fld → ℝ → Prop
  effective : ∀ K : Fld, ∀ [NumberField K], finrank ℚ K ≤ D →
    ∀ t : ℝ, H ≤ t → C * height K ^ 2 ≤ Real.log t →
      |delta K t| ≤ M * rate c t ∨
      ∃ β : ℝ, zero K β ∧ |delta K t| ≤ M * (rate c t + t ^ β)
  inherit : ∀ K : Fld, ∀ [NumberField K], finrank ℚ K ≤ D →
    ∀ β : ℝ, zero K β → 1 - β < 1 / (b * height K) →
      ∃ J : Fld, ∃ (_ : NumberField J) (_ : IsGalois ℚ J),
        J ≤ K ∧ exceptional J ∧ beta J = β

end ECPoints.Exclusion.PrimeIdeals.Scalar

#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.height_pos
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.degree_le
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.height_le
