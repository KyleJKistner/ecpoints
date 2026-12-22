import Bridge.PowerReplacementCommonScalar

/-!
# The existing single-class input also supplies the ordinary law

This direction accounts for ramification and higher residue degrees.
It does not require any normality of the cyclic fixed fields.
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

open ECPoints.PowerLocal
variable {L : Fld} [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem index_le {a A : ℕ} (h : a ≤ A) {t : ℝ} (ht : 1 < t)
    (hl : height L ^ A < t) : height L ^ a < t := by
  rcases le_total (height L) 1 with low|high
  · exact lt_of_le_of_lt (pow_le_one₀ (height_pos L).le low) ht
  exact lt_of_le_of_lt (pow_le_pow_right₀ high h) hl

omit [IsGalois ℚ L] in
theorem disc_radical : Discriminant.radical ∅ L ∣ (discr L).natAbs := by
  apply Discriminant.radical_dvd
  intro p _ hp h
  exact hp (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h))

theorem from_classes {t c : ℝ} {D : ℕ} (ht : 0 ≤ t) (hd : finrank ℚ L ≤ D)
    (hl : height L ^ 2 ≤ t) (hs : Real.sqrt t ≤ rate c t)
    (classes : ∀ z : ConjClasses (Gal(L/ℚ)), PrimeError L
        (fun x => ConjClasses.mk x = z) t (rate c t)) :
    CyclicIdeals L t (loss 1 ∅ D * rate c t) := by
  have he : RationalError L t (D * rate c t) := by
    intro R stable _
    exact ClassCount.event L R t ((Real.sqrt_nonneg _).trans hs) hd stable classes
  have hp := Int.natAbs_pos.mpr (discr_ne_zero L)
  have log : Real.log (discr L).natAbs ≤ rate c t := by
    refine le_trans ?_ ((Real.le_sqrt_of_sq_le hl).trans hs)
    exact Real.log_le_log (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  intro C hC _
  apply (cyclic_of_rational L ∅ hp (le_refl _) disc_radical ht he C hC).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have lg := div_le_div_of_nonneg_right log
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rw [loss,Finset.card_empty,Nat.cast_zero,Nat.cast_one,add_zero,add_zero,add_mul,
    add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith only [hs,lg]

/-- The two laws have literally the same bad fields, discriminants,
quadratics and zero thresholds.  Only the endpoint scale changes. -/
theorem class_law {D : ℕ} (W : RationalLaw D) :
    ∃ A : IdealLaw D, A.bad = W.bad ∧ A.exceptional = W.exceptional ∧ A.beta = W.beta ∧
      A.c = W.c ∧ A.C = W.C := by
  obtain ⟨X,hX⟩ := (Sparse.ideal_corrections W.c).exists
  let V : IdealLaw D :=
    { bad := W.bad
      exceptional := W.exceptional
      beta := W.beta
      sparse := W.sparse
      quad := W.quad
      lt := W.lt
      A := max W.A 2
      C := W.C
      c := W.c
      H := max 2 (max W.H (Selected.lower X))
      K := loss 1 ∅ D
      K_nonneg := loss_nonneg _ _ (Nat.cast_nonneg _)
      C_pos := W.C_pos
      c_pos := W.c_pos
      count := by
        intro M _ _ hd t ht size tests
        obtain ⟨u,v,w⟩ := (show (2 : ℝ) ≤ t ∧ W.H ≤ t ∧ Selected.lower X ≤ t by
          simpa only [max_le_iff] using ht)
        have pos : 1 < t := lt_of_lt_of_le (by norm_num) u
        exact from_classes (zero_lt_one.trans pos).le hd
          (index_le (L := M) (le_max_right _ _) pos size).le (hX t w).2
          (W.count M hd t v (index_le (L := M) (le_max_left _ _) pos size) tests) }
  exact ⟨V,rfl,rfl,rfl,rfl,rfl⟩

end ECPoints.Exclusion.PrimeIdeals.Scalar

#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.index_le
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.disc_radical
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.from_classes
#print axioms ECPoints.Exclusion.PrimeIdeals.Scalar.class_law
