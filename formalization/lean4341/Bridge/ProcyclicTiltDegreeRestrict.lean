import Bridge.PowerLOSClass

/-!
# A rational counting law passes to smaller degree bounds
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree
open Filter Finset
open scoped Topology Classical



open ECPoints.Exclusion ECPoints.Exclusion.Sparse
open OAI.NumberTheory.RankCircuits.XL North

variable {d D : ℕ}

theorem window_le (bad : IntermediateField ℚ QB → Prop) (Y : ℕ) (le : d ≤ D) :
    (window d bad Y).card ≤ (window D bad Y).card := by
  let lift (A : Fields d) : Fields D :=
    ⟨A.val,A.property.1,A.property.2.1,A.property.2.2.trans le⟩
  refine Finset.card_le_card_of_injOn lift ?_ ?_
  · intro A hA
    exact (mem_window bad Y _).mpr ((mem_window bad Y A).mp hA)
  intro A _ B _ he
  exact Subtype.ext (congrArg (fun U : Fields D => U.val) he)

theorem los_le {bad : IntermediateField ℚ QB → Prop}
    (hd : 2 ≤ d) (le : d ≤ D) (h : LOS D (epsilon D) bad) :
    LOS d (epsilon d) bad := by
  obtain ⟨C,hC,est⟩ := h
  refine ⟨C,hC,?_⟩
  intro Y hy
  have hY : (1 : ℝ) ≤ Y := Nat.one_le_cast.mpr (by omega)
  refine ((Nat.cast_le.mpr (window_le bad Y le)).trans (est Y hy)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Real.log_nonneg hY) C)
  apply Real.rpow_le_rpow_of_exponent_le hY
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num))

def restrict (hd : 2 ≤ d) (le : d ≤ D) (W : RationalLaw D) : RationalLaw d where
  bad := W.bad
  exceptional := W.exceptional
  beta := W.beta
  sparse := los_le hd le W.sparse
  quad := W.quad
  lt := W.lt
  A := W.A
  C := W.C
  c := W.c
  H := W.H
  C_pos := W.C_pos
  c_pos := W.c_pos
  count L _ _ hL := W.count L (hL.trans le)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.window_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.los_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.restrict
