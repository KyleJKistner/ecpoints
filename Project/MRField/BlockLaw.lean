import MRField.RecordLaw
import MRField.GoodGrid

/-!
# The exact marginal on any finite block of alternatives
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
variable {D P Q : Type} [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]

theorem reindex (e : P ≃ Q) :
    (Measure.infinitePi fun _ : Q => μ).map (fun z i => z (e i)) =
      Measure.infinitePi fun _ : P => μ := by
  have he : (fun z : Q → D => fun i => z (e i)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => D) e.symm) := by
    funext z n
    obtain ⟨m,rfl⟩ := e.symm.surjective n
    rw [MeasurableEquiv.piCongrLeft_apply_apply,e.apply_symm_apply]
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : P => μ) e.symm

theorem projection {e : P → Q} (he : Function.Injective e) :
    (Measure.infinitePi fun _ : Q => μ).map (fun z i => z (e i)) =
      Measure.infinitePi fun _ : P => μ := by
  let f := Equiv.ofInjective e he
  have h : (fun z : Q → D => fun i => z (e i)) =
      (fun z : (Set.range e) → D => fun i => z (f i)) ∘ (Set.range e).domRestrict := rfl
  rw [h,← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.infinitePi_map_restrict',reindex]

variable [Fintype P] [DecidableEq P] [Fintype D] [Nonempty D] [MeasurableSingletonClass D]

theorem draw_list {e : P → ℕ} (he : Function.Injective e) :
    (Measure.infinitePi fun _ : ℕ => uniformOn (univ : Set D)).map (fun z i => z (e i)) =
      uniformOn (univ : Set (P → D)) := by
  rw [projection _ he,Measure.infinitePi_eq_pi,uniform_product (fun _ : P => D)]

variable (X : ι → Type) [∀ i, MeasurableSpace (X i)]
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSingletonClass (X i)]
  [Fintype ι] [DecidableEq ι] {M : ℕ}

def subgrid (f : ι → Fin M → ℕ) (z : Options X) : Uniform.Grid X M :=
  fun i j => z i (f i j)

theorem subgrid_law {f : ι → Fin M → ℕ} (hf : ∀ i, Function.Injective (f i)) :
    (draw X).map (subgrid X f) = uniformOn (univ : Set (Uniform.Grid X M)) := by
  unfold draw subgrid
  rw [Measure.infinitePi_map_pi (X := fun i => ℕ → X i)
    (μ := fun i => Measure.infinitePi fun _ : ℕ => uniformOn (univ : Set (X i)))
    (Y := fun i => Fin M → X i) (f := fun i z j => z (f i j))
    (fun i => measurable_pi_iff.mpr fun _ => measurable_pi_apply _)]
  have h (i : ι) := draw_list (D := X i) (hf i)
  simp_rw [h]
  rw [Measure.infinitePi_eq_pi,uniform_product]

theorem subgrid_prob {f : ι → Fin M → ℕ} (hf : ∀ i, Function.Injective (f i))
    (P : Uniform.Grid X M → Prop) :
    (draw X).real {z | P (subgrid X f z)} = Uniform.prob P := by
  have hm : Measurable (subgrid X f) := measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun j => (measurable_pi_apply (f i j)).comp (measurable_pi_apply i)
  rw [← uniform_real,← subgrid_law X hf,Measure.real,Measure.real,
    Measure.map_apply hm (Set.toFinite _).measurableSet]
  rfl

end MRField.Arrays
#print axioms MRField.Arrays.subgrid_prob
