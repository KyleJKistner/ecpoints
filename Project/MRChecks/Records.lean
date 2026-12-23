import MRChecks.Sampling
import MRChecks.Relabel
import MRChecks.Forcing

/-!
# Conditional support from finite records

The fresh tag missed by a corner may depend on the corner. Each such
predicate has a representative on the smaller sigma field. The estimate
for a cylinder needs only the errors in the finite sampling experiment.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Records

open Set Filter MeasureTheory MRChecks.Support
open scoped MeasureTheory

variable {Ω : Type} {ambient : MeasurableSpace Ω} (μ : Measure Ω)
    {ι : Type} [DecidableEq ι] (C : Finset (Relabel.Tag ι) → Set (Set Ω))

inductive Hidden (m : MeasurableSpace Ω) : Set Ω → Prop where
  | missing (E : Set Ω) (hm : MeasurableSet[ambient] E)
      (keep avoid : Finset (Relabel.Tag ι)) (off : Disjoint keep avoid)
      (inv : Relabel.Invariant (ambient := ambient) μ C E keep)
      (contains : ∀ I U, Disjoint I avoid → U ∈ C I → MeasurableSet[m] U) :
      Hidden m E
  | inter (E D : Set Ω) (he : Hidden m E) (hd : Hidden m D) : Hidden m (E ∩ D)

variable [IsProbabilityMeasure μ]

theorem representative (gen : Relabel.Generated (ambient := ambient) C)
    {m : MeasurableSpace Ω} {E : Set Ω} (he : Hidden μ C m E) :
    ∃ V, MeasurableSet[m] V ∧ V =ᵐ[μ] E := by
  induction he with
  | missing _ hm _ _ off inv contains =>
    exact Relabel.measurable (ambient := ambient) μ gen hm inv off m contains
  | inter _ _ _ _ a b =>
    obtain ⟨A,ma,ea⟩ := a
    obtain ⟨B,mb,eb⟩ := b
    refine ⟨A ∩ B,ma.inter mb,?_⟩
    filter_upwards [ea,eb] with x hx hy
    exact congrArg₂ And hx hy

variable (p : ℕ) [Fact p.Prime] (B E : Set Ω) (m n : MeasurableSpace Ω)

/-- Hypotheses on the old face, other corners, readout and finite
experiments. The old event and corners may use arbitrarily many records. -/
structure Step where
  cylinder : Set (Set Ω)
  gen : m = MeasurableSpace.generateFrom cylinder
  pi : IsPiSystem cylinder
  all : univ ∈ cylinder
  F : Set Ω
  next : MeasurableSet[n] F
  O : Set Ω
  old : Hidden μ C m O
  required : Set Ω
  corners : Hidden μ C m required
  sub : required ≤ᵐ[μ] O
  force : required ∩ B ≤ᵐ[μ] F
  sampling : ∀ A ∈ cylinder, Sampling.attainable p
    (∫ x in A, Cylinder.centered F O (1/(p:ℝ)) x ∂μ)
  copies : Recurrence.box μ (E \ wins μ (p:ℝ) m n B) (required \ wins μ (p:ℝ) m n B)

theorem experiment (gen : Relabel.Generated (ambient := ambient) C)
    (d : Step μ C p B E m n) :
    Nonempty (Forcing.Experiment μ p B E m n) := by
  obtain ⟨O,mo,eo⟩ := representative μ C gen d.old
  obtain ⟨D,md,ed⟩ := representative μ C gen d.corners
  refine ⟨⟨d.cylinder,d.F,O,D,d.gen,d.pi,d.all,d.next,mo,md,?_,?_,?_,?_⟩⟩
  · filter_upwards [ed,eo,d.sub] with x hx hy hh
    exact fun h => hy.symm ▸ (hh (hx ▸ h))
  · filter_upwards [ed,d.force] with x hx hh
    intro hu
    exact hh ⟨hx ▸ hu.1,hu.2⟩
  · intro A ha
    have eq : Cylinder.centered d.F O (1/(p:ℝ)) =ᵐ[μ]
        Cylinder.centered d.F d.O (1/(p:ℝ)) := by
      filter_upwards [eo] with x hx
      change (x ∈ O) = (x ∈ d.O) at hx
      by_cases y : x ∈ O
      · have v : x ∈ d.O := hx ▸ y
        simp [Cylinder.centered,y,v]
      · have v : x ∉ d.O := hx ▸ y
        simp [Cylinder.centered,y,v]
    rw [integral_congr_ae (ae_restrict_of_ae eq)]
    exact Sampling.trials (d.sampling A ha)
  · obtain ⟨j,T,start,repeatable,last⟩ := d.copies
    refine ⟨j,T,start,repeatable,?_⟩
    filter_upwards [ed,last] with x hx hh
    exact fun h => ⟨hx.symm ▸ (hh h).1,(hh h).2⟩

theorem success (gen : Relabel.Generated (ambient := ambient) C)
    (d : Step μ C p B E m n) (hn : n ≤ ambient) (inc : m ≤ n) (hb : MeasurableSet[ambient] B) :
    E ≤ᵐ[μ] wins μ (p:ℝ) m n B := by
  obtain ⟨t⟩ := experiment μ C p B E m n gen d
  exact Forcing.success μ p B E m n hn inc hb t

end MRChecks.Records
#print axioms MRChecks.Records.success
