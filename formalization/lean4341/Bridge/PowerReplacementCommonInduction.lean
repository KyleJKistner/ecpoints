import Bridge.PowerReplacementCommonEffective

/-!
# Degree induction on normal subfields

The signed difference only uses fields below strictly smaller normal
subextensions.  Bounding all their subfields simultaneously handles
the possibly nonnormal fixed fields in the ordinary count law.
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
namespace Input
variable {D : ℕ} (W : Input D)

def budget : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * W.M + W.B * budget n

theorem budget_nonneg (n : ℕ) : 0 ≤ W.budget n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [budget]
    exact add_nonneg (mul_nonneg (by norm_num) W.factor)
      (mul_nonneg (Nat.cast_nonneg _) ih)

variable {L J : Fld} [NumberField L] [NumberField J] [IsGalois ℚ J]
    {t : ℝ} (ht : W.H ≤ t) (size : height L ^ W.A < t)
    (tests : W.admissible L t) (bound : finrank ℚ L ≤ D)

omit [NumberField L] [IsGalois ℚ J] in
theorem lower_sum {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : n ≤ W.B)
    (s : Fin n → Lower J) (h : ∀ i, |delta (s i).K t| ≤ r) :
    |∑ i, (s i).sign * delta (s i).K t| ≤ W.B * r := by
  calc
    _ ≤ ∑ i, |(s i).sign * delta (s i).K t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, r := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (s i).unit).trans (h i)
    _ = (n : ℝ) * r := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hr

include ht size tests bound in
theorem descend (n : ℕ) :
    ∀ J : Fld, ∀ [NumberField J] [IsGalois ℚ J], J ≤ L → finrank ℚ J ≤ n →
    ∀ K : Fld, ∀ [NumberField K], K ≤ J → |delta K t| ≤ W.budget n * rate W.c t := by
  induction n with
  | zero =>
    intro J _ _ _ h
    exact False.elim ((not_lt_of_ge h) (Module.finrank_pos (R := ℚ) (M := J)))
  | succ n ih =>
    intro J _ _ hj hd K _ hk
    have rp := (W.positive ht).le
    rw [budget]
    by_cases hb : W.bad J
    · exact (W.screened ht tests hj hb ((degree_le hj).trans bound) hk).trans
        (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (W.budget_nonneg n))) rp)
    have good : ordinary W.A W.B W.c W.H W.M J := by
      by_contra h
      exact hb (Or.inl h)
    obtain ⟨m,hm,s,estimate⟩ := good K hk
    have hsize := lt_of_le_of_lt
      (pow_le_pow_left₀ (height_pos J).le (height_le hj) W.A) size
    have ord := estimate t ht hsize
    have lower := W.lower_sum (t := t) (mul_nonneg (W.budget_nonneg n) rp) hm s
      (fun i => ih _ ((s i).below.trans hj) (Nat.le_of_lt_succ ((s i).smaller.trans_le hd))
        _ (s i).sub)
    have h := (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ord))
    calc
      _ ≤ W.M * rate W.c t + W.B * (W.budget n * rate W.c t) :=
        h.trans (add_le_add_right lower _)
      _ ≤ 2 * W.M * rate W.c t + W.B * (W.budget n * rate W.c t) :=
        add_le_add_left (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left W.factor (by norm_num)) rp) _
      _ = _ := by ring

include ht size tests bound in
theorem counts [IsGalois ℚ L] :
    CyclicIdeals L t (W.budget D * rate W.c t) := by
  intro C _ _
  exact (W.descend ht size tests bound D L le_rfl bound _ (fixed_le L C)).trans
    (le_mul_of_one_le_left (mul_nonneg (W.budget_nonneg D) (W.positive ht).le)
      (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := fixed L C))))

/-- The single input is sufficient at every fixed ambient degree cap. -/
def law : IdealLaw D where
  bad := W.bad
  exceptional := W.exceptional
  beta := W.beta
  sparse := W.sparse
  quad := W.quad
  lt := W.lt
  A := W.A
  C := W.C
  c := W.c
  H := W.H
  K := W.budget D
  K_nonneg := W.budget_nonneg D
  C_pos := W.C_pos
  c_pos := W.pos
  count L _ _ hd _ ht size tests := W.counts (L := L) ht size tests hd

end Input
end ECPoints.Exclusion.PrimeIdeals.Scalar

#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.Input.budget_nonneg
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.Input.lower_sum
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.Input.descend
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.Input.counts
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.Input.law
