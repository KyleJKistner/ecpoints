import MRField.RealCutoff

/-! # An explicit limit on cyclic fields and the nonvanishing denominator -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace MRField.RealCutoff
open Filter
open scoped Classical Topology
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k) {p m : ℕ}

theorem explicit_limit (hQ : QuestionA A p m) :
    Tendsto (fun X : ℝ =>
      (({L : Ext k | Cyclic (p^m) L ∧ (conductor L : ℝ) ≤ X ∧
        Function.Bijective (A.map (IsScalarTower.toAlgHom k k L))}.ncard : ℝ) /
        ({L : Ext k | Cyclic (p^m) L ∧ (conductor L : ℝ) ≤ X}.ncard : ℝ)))
      atTop (𝓝 1) := by
  have h := (iff_question A p m).mpr hQ
  unfold density ball unchanged fraction at h
  simpa only [Set.mem_setOf_eq,and_assoc] using h

theorem denominator (hp : p ≠ 0) (hQ : QuestionA A p m) :
    ∀ᶠ X in atTop, (ball k (p^m) X).Finite ∧ 0 < (ball k (p^m) X).ncard := by
  have h := (iff_question A p m).mpr hQ
  have pos : ∀ᶠ X in atTop, 0 < fraction (ball k (p^m) X) (unchanged A) :=
    h.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [pos,eventually_ge_atTop (0 : ℝ)] with X hX hx
  constructor
  · rw [ball_eq _ hx]
    exact fields_finite k _ (pow_ne_zero m hp)
  apply Nat.pos_of_ne_zero
  intro hz
  simp [fraction,hz] at hX

end MRField.RealCutoff
#print axioms MRField.RealCutoff.explicit_limit
#print axioms MRField.RealCutoff.denominator
