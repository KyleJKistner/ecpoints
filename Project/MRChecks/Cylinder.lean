import MRChecks.Support

/-!
# From cylinder tests to a support drop

A pi-system describes intersections of finitely many events that each
miss an index. The old event itself need not be such a cylinder.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Cylinder

open MeasureTheory Set Filter MRChecks.Support
open scoped MeasureTheory

variable {Ω : Type} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {m n : MeasurableSpace Ω} {C : Set (Set Ω)} {F O : Set Ω}

omit [IsProbabilityMeasure μ] in
theorem from_cylinders (hm : m ≤ m₀) (hgen : m = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (hu : Set.univ ∈ C) (f : Ω → ℝ) (int : Integrable f μ)
    (test : ∀ A ∈ C, ∫ x in A, f x ∂μ = 0) :
    ∀ A, MeasurableSet[m] A → ∫ x in A, f x ∂μ = 0 := by
  have z : ∫ x, f x ∂μ = 0 := by simpa using test _ hu
  refine MeasurableSpace.induction_on_inter
    (C := fun A _ => ∫ x in A, f x ∂μ = 0) hgen hpi (by simp) test ?_ ?_
  · intro A hA ih
    rw [setIntegral_compl (hm _ hA) int, z, ih, sub_zero]
  · intro g hd hg ih
    rw [integral_iUnion (fun i => hm _ (hg i)) hd int.integrableOn]
    simp only [ih,tsum_zero]

def centered (F O : Set Ω) (q : ℝ) : Ω → ℝ :=
  O.indicator (fun x => F.indicator (fun _ => (1 : ℝ)) x - q)

/-- Conditional mean of the event indicator, on the old event only. -/
theorem uniform {q : ℝ} (hm : m ≤ m₀) (hgen : m = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (hu : Set.univ ∈ C) (hf : MeasurableSet[m₀] F)
    (ho : MeasurableSet[m] O)
    (test : ∀ A ∈ C, ∫ x in A, centered F O q x ∂μ = 0) :
    ∀ᵐ x ∂μ, x ∈ O → cp μ m F x = q := by
  let f : Ω → ℝ := F.indicator (fun _ => 1)
  let g : Ω → ℝ := fun _ => q
  have fi : Integrable f μ := (integrable_const (μ := μ) (1 : ℝ)).indicator hf
  have gi : Integrable g μ := integrable_const (μ := μ) q
  have zi : Integrable (centered F O q) μ := (fi.sub gi).indicator (hm _ ho)
  have z := from_cylinders μ hm hgen hpi hu _ zi test
  have eq : O.indicator g =ᵐ[μ] μ[O.indicator f | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (fi.indicator (hm _ ho))
      (fun _ _ _ => (gi.indicator (hm _ ho)).integrableOn) ?_
      ((stronglyMeasurable_const.indicator ho).aestronglyMeasurable)
    intro A hA _
    have hz := z A hA
    change ∫ x in A, O.indicator (fun x => f x - g x) x ∂μ = 0 at hz
    rw [setIntegral_indicator (hm _ ho), integral_sub fi.integrableOn gi.integrableOn] at hz
    rw [setIntegral_indicator (hm _ ho), setIntegral_indicator (hm _ ho)]
    exact (sub_eq_zero.mp hz).symm
  filter_upwards [eq.trans (condExp_indicator (m := m) fi ho)] with x hx hx'
  rw [indicator_of_mem hx',indicator_of_mem hx'] at hx
  exact hx.symm

/-- An obstruction measurable one step later and the old cylinder tests
suffice to show success on the event of compatible other corners. -/
theorem force_step {B E : Set Ω} {p : ℝ}
    (hn : n ≤ m₀) (hmn : m ≤ n) (hgen : m = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (hu : Set.univ ∈ C)
    (hb : MeasurableSet[m₀] B) (hf : MeasurableSet[n] F)
    (ho : MeasurableSet[m] O) (he : MeasurableSet[m] E) (inc : E ≤ᵐ[μ] O)
    (obstruction : E ∩ B ≤ᵐ[μ] F)
    (test : ∀ A ∈ C, ∫ x in A, centered F O (1/p) x ∂μ = 0) :
    E ≤ᵐ[μ] wins μ p m n B := by
  have u := uniform μ (hmn.trans hn) hgen hpi hu (hn _ hf) ho test
  apply witness μ hn hmn hb he hf obstruction
  filter_upwards [u,inc] with x hx hi hx'
  exact (hx (hi hx')).le

end MRChecks.Cylinder
#print axioms MRChecks.Cylinder.force_step
