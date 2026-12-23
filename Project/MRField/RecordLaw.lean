import MRField.OptionRecords
import MRField.ArrayShape
import MRField.Disintegrate

/-!
# Exchangeability and the exact one-vertex marginal of the record law
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Arrays
open Set Filter MeasureTheory Topology
open MRChecks MRChecks.Relabel MRChecks.Tags
open scoped Classical MeasureTheory
variable {k : ℕ} {ι Γ L Y : Type}

open Sampling

variable {X : ι → Type} (R : Rules X Y) [MeasurableSpace Y]
  [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSpace (X i)]
  [∀ i, MeasurableSingletonClass (X i)] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

def Rules.law : ProbabilityMeasure (Space ι Y) :=
  ⟨(draw X).map R.record,inferInstance⟩

theorem Rules.symmetric {σ : Perm ι} (h : Directions σ) :
    R.law.map (action σ) = R.law := by
  apply Subtype.ext
  change ((draw X).map R.record).map (action σ) = (draw X).map R.record
  have hc : (action σ) ∘ R.record = R.record ∘ permute X σ := by
    rw [action_eq h]
    exact funext fun z => (R.natural h z).symm
  rw [Measure.map_map (action σ).measurable R.measurable,hc,
    ← Measure.map_map R.measurable (measurable_permute X σ),invariant X h]

theorem Rules.marginal [MeasurableSingletonClass Y] [Finite Y]
    (x : Vertex ι) (P : Y → Prop) :
    (R.law : Measure (Space ι Y)).real {ω | P (ω (cell x))} = Uniform.prob (fun z => P (R.vertex z)) := by
  have hm : MeasurableSet {ω : Space ι Y | P (ω (cell x))} :=
    measurable_pi_apply (cell x) (Set.toFinite {y | P y}).measurableSet
  change ((draw X).map R.record).real _ = _
  rw [Measure.real,Measure.map_apply R.measurable hm]
  exact point_prob X x (fun z => P (R.vertex z))

theorem Rules.positive [MeasurableSingletonClass Y] [Finite Y] {ε : ℝ}
    (x : Vertex ι) {P : Y → Prop} (h : Uniform.Dense ε (fun z => P (R.vertex z))) :
    ε < (R.law : Measure (Space ι Y)).real {ω | P (ω (cell x))} := by
  rw [R.marginal x P,Uniform.uniform,lt_div_iff₀ (by positivity),← Nat.card_eq_fintype_card]
  exact h

end MRField.Arrays
#print axioms MRField.Arrays.Rules.symmetric
#print axioms MRField.Arrays.Rules.positive
