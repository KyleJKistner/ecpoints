import Bridge.PowerReplacementCommonScalar

/-!
# Removing the real-zero term, also in nonnormal fixed fields

Only exceptional quadratic subfields require a separate gap.  The
ambient hypotheses do not need bounds on the zeros of every nonnormal
subfield or on zeros in any varying family of quadratic fields.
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

def bad (J : Fld) := ¬ ordinary W.A W.B W.c W.H W.M J ∨ W.exceptional J

def admissible (L : Fld) (t : ℝ) : Prop :=
  ∀ J : Fld, ∀ [NumberField J] [IsGalois ℚ J], J ≤ L → W.bad J →
    W.C * height J ^ 2 ≤ Real.log t ∧
    (W.exceptional J → 1 / (40 * Real.sqrt (Real.log t)) ≤ 1 - W.beta J)

theorem C_pos : 0 < W.C := lt_of_lt_of_le (sq_pos_of_pos W.b_pos) W.enough

theorem positive {t : ℝ} (ht : W.H ≤ t) : 0 < rate W.c t :=
  mul_pos (zero_lt_one.trans_le (W.large.le.trans ht)) (Real.exp_pos _)

theorem absorb {t β : ℝ} (ht : W.H ≤ t)
    (gap : 1 / (40 * Real.sqrt (Real.log t)) ≤ 1 - β) :
    t ^ β ≤ rate W.c t := by
  have ht' := W.large.trans_le ht
  have pt := zero_lt_one.trans ht'
  have hl := Real.log_pos ht'
  have hd := Real.sqrt_pos.mpr hl
  have h1 : W.c ≤ (1 - β) * Real.sqrt (Real.log t) := by
    refine W.small.trans ?_
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 40)]
    convert (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 40) hd)).mp gap using 1
    ring_nf
  have h2 := mul_le_mul_of_nonneg_right h1 hd.le
  rw [mul_assoc (1 - β),Real.mul_self_sqrt hl.le] at h2
  rw [Real.rpow_def_of_pos pt,rate]
  calc
    _ ≤ Real.exp (Real.log t + -W.c * Real.sqrt (Real.log t)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add,Real.exp_log pt]

variable {L J K : Fld} [NumberField J] [IsGalois ℚ J] [NumberField K]
    {t : ℝ} (ht : W.H ≤ t) (tests : W.admissible L t)

include tests in
theorem gap (hJ : J ≤ L) (hb : W.bad J) (hd : finrank ℚ J ≤ D)
    (hK : K ≤ J) {β : ℝ} (hβ : W.zero K β) :
    1 / (40 * Real.sqrt (Real.log t)) ≤ 1 - β := by
  by_cases close : 1 - β < 1 / (W.b * height K)
  · obtain ⟨F,instN,instG,hF,e,rfl⟩ := W.inherit K ((degree_le hK).trans hd) β hβ close
    exact (tests F (hF.trans (hK.trans hJ)) (Or.inr e)).2 e
  refine le_trans ?_ (le_of_not_gt close)
  have bh := mul_pos W.b_pos (height_pos K)
  have hs : W.b * height K ≤ Real.sqrt (Real.log t) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (mul_le_mul W.enough (pow_le_pow_left₀ (height_pos K).le (height_le hK) 2)
      (sq_nonneg _) W.C_pos.le).trans (tests J hJ hb).1
  exact one_div_le_one_div_of_le bh
    (hs.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)))

include ht tests in
theorem screened (hJ : J ≤ L) (hb : W.bad J) (hd : finrank ℚ J ≤ D)
    (hK : K ≤ J) : |delta K t| ≤ 2 * W.M * rate W.c t := by
  have size : W.C * height K ^ 2 ≤ Real.log t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_pos K).le (height_le hK) 2)
      W.C_pos.le).trans (tests J hJ hb).1
  rcases W.effective K ((degree_le hK).trans hd) t ht size with h | ⟨β,hβ,h⟩
  · exact h.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left W.factor (by norm_num)) (W.positive ht).le)
  refine h.trans ?_
  have u := W.absorb ht (W.gap tests hJ hb hd hK hβ)
  calc
    _ ≤ W.M * (rate W.c t + rate W.c t) := by gcongr; exact W.factor
    _ = _ := by ring

end Input
end ECPoints.Exclusion.PrimeIdeals.Scalar

#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.Input.C_pos
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.Input.positive
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.Input.absorb
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.Input.gap
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.Input.screened
