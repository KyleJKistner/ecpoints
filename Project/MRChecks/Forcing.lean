import MRChecks.Cylinder
import MRChecks.Masked
import MRChecks.Recurrence

/-!
# From finite trials and missing-corner implications to success

The trial for a particular cylinder approximates its centered integral.
The permutation model approximates each signed marginal of its doubled
grid. This is the part where the arithmetic sampling estimate is used.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Forcing

open MeasureTheory Filter Set MRChecks.Support
open scoped MeasureTheory

variable {Ω : Type} {ambient : MeasurableSpace Ω} (μ : Measure Ω)
    (p : ℕ) [Fact p.Prime] (B E : Set Ω) (m n : MeasurableSpace Ω)

/-- The three events are the phase test F, the old face O, and the other
required corners C. At the last stage we double the event of failure
within E, in each direction of the larger box. -/
structure Experiment where
  cyl : Set (Set Ω)
  F : Set Ω
  O : Set Ω
  C : Set Ω
  generates : m = MeasurableSpace.generateFrom cyl
  pi_system : IsPiSystem cyl
  all : univ ∈ cyl
  next_meas : MeasurableSet[n] F
  old_meas : MeasurableSet[m] O
  corners_meas : MeasurableSet[m] C
  old_included : C ≤ᵐ[μ] O
  punctured : C ∩ B ≤ᵐ[μ] F
  trials : ∀ A ∈ cyl, Masked.approximated p
    (∫ x in A, Cylinder.centered F O (1/(p:ℝ)) x ∂μ)
  copies : Recurrence.box μ (E \ wins μ (p:ℝ) m n B) (C \ wins μ (p:ℝ) m n B)

variable [IsProbabilityMeasure μ]

theorem success (hn : n ≤ ambient) (step : m ≤ n) (hB : MeasurableSet[ambient] B)
    (data : Experiment μ p B E m n) : E ≤ᵐ[μ] wins μ (p : ℝ) m n B := by
  have checks := fun A hA => Masked.vanishes (data.trials A hA)
  have proper := Cylinder.force_step μ hn step data.generates data.pi_system data.all
    hB data.next_meas data.old_meas data.corners_meas data.old_included data.punctured checks
  exact Recurrence.promote μ data.copies proper

end MRChecks.Forcing
#print axioms MRChecks.Forcing.success
