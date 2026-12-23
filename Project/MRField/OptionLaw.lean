import MRField.ArraySpace
import MRField.UniformSwap
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

/-!
# The law of countably many independent options in each direction
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Arrays
open Set Filter MeasureTheory Topology
open MRChecks MRChecks.Relabel MRChecks.Tags
open scoped Classical MeasureTheory
variable {k : ℕ} {ι Γ L Y : Type}
open ProbabilityTheory Sampling
variable (X : ι → Type) [∀ i, MeasurableSpace (X i)]


abbrev Options (X : ι → Type) := ∀ i, ℕ → X i

def draw : Measure (Options X) :=
  Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => uniformOn (univ : Set (X i))

def atPoint (x : Vertex ι) (z : Options X) : ∀ i, X i := fun i => z i (x i)

theorem measurable_atPoint (x : Vertex ι) : Measurable (atPoint X x) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply (x i)).comp (measurable_pi_apply i)

variable [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

instance isProbDraw : IsProbabilityMeasure (draw X) := by
  unfold draw
  infer_instance

theorem marginal (x : Vertex ι) :
    (draw X).map (atPoint X x) =
      Measure.infinitePi (fun i => uniformOn (univ : Set (X i))) := by
  unfold draw atPoint
  rw [Measure.infinitePi_map_pi (X := fun i => ℕ → X i)
    (μ := fun i => Measure.infinitePi fun _ : ℕ => uniformOn (univ : Set (X i)))
    (Y := X) (f := fun i z => z (x i))
    (fun i => measurable_pi_apply (x i))]
  simp_rw [Measure.infinitePi_map_eval]

variable [Fintype ι] [DecidableEq ι] [∀ i, MeasurableSingletonClass (X i)]

omit [∀ i, Nonempty (X i)] in
theorem uniform_product :
    Measure.pi (fun i => uniformOn (univ : Set (X i))) =
      uniformOn (univ : Set (∀ i, X i)) := by
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.pi_singleton]
  simp only [uniformOn_univ,Measure.count_singleton,one_div,Fintype.card_pi,Nat.cast_prod]
  symm
  exact ENNReal.prod_inv_distrib fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _)

theorem at_vertex (x : Vertex ι) :
    (draw X).map (atPoint X x) = uniformOn (univ : Set (∀ i, X i)) := by
  rw [marginal,Measure.infinitePi_eq_pi,uniform_product]

theorem uniform_real {D : Type} [MeasurableSpace D] [MeasurableSingletonClass D]
    [Fintype D] (P : D → Prop) :
    (uniformOn (univ : Set D)).real {z | P z} = Uniform.prob P := by
  rw [Measure.real,uniformOn_univ,Measure.count_apply_finite _ (Set.toFinite _),
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,Uniform.uniform]
  congr 2
  exact (Set.ncard_eq_toFinset_card _ _).symm

theorem point_prob (x : Vertex ι) (P : (∀ i, X i) → Prop) :
    (draw X).real {z | P (atPoint X x z)} = Uniform.prob P := by
  rw [← uniform_real,← at_vertex X x,Measure.real,Measure.real,
    Measure.map_apply (measurable_atPoint X x) (Set.toFinite _).measurableSet]
  rfl

end MRField.Arrays
#print axioms MRField.Arrays.point_prob
