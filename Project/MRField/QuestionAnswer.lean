import MRField.PointStatement
import MRField.LayerConclusion
import MRField.Release.MRGeometry.LayerActual

/-!
# Point stability in cyclic extensions of odd prime-power degree

Extensions are subfields of a fixed algebraic closure. The cutoff is the
absolute norm of the finite conductor. The natural map on the full groups
of rational points is bijective on a set of extensions of density one.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 10500
namespace MRField
open Filter
open scoped Classical Topology
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
    {p m : ℕ}

theorem answer (prime : p.Prime) (odd : 2 < p) (positive : 0 < m) :
    QuestionA A p m := by
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  apply (MRGeometry.Base.question A prime.ne_zero (r+1)).mpr
  obtain ⟨C⟩ := MRGeometry.Layer.constituents (MRGeometry.Base.view A) p
  exact Sampling.question_of_constituents C odd

/-- Mazur–Rubin Question A with real conductor cutoffs. -/
theorem mazurRubinQuestionA (prime : p.Prime) (odd : 2 < p) (positive : 0 < m) :
    Tendsto (fun X : ℝ =>
      (({L : Ext k | Cyclic (p^m) L ∧ (conductor L : ℝ) ≤ X ∧
        Function.Bijective (A.map (IsScalarTower.toAlgHom k k L))}.ncard : ℝ) /
        ({L : Ext k | Cyclic (p^m) L ∧ (conductor L : ℝ) ≤ X}.ncard : ℝ)))
      atTop (𝓝 1) :=
  RealCutoff.explicit_limit A (answer A prime odd positive)

include A in
theorem conductor_count (prime : p.Prime) (odd : 2 < p) (positive : 0 < m) :
    ∀ᶠ X in atTop, (RealCutoff.ball k (p^m) X).Finite ∧
      0 < (RealCutoff.ball k (p^m) X).ncard :=
  RealCutoff.denominator A prime.ne_zero (answer A prime odd positive)

end MRField
#print axioms MRField.answer
#print axioms MRField.mazurRubinQuestionA
#print axioms MRField.conductor_count
