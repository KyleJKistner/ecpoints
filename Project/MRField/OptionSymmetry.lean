import MRField.OptionLaw
import MRField.ArrayAction

/-!
# The independent law is invariant under all within-direction permutations
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Arrays
open Set Filter MeasureTheory Topology
open MRChecks MRChecks.Relabel MRChecks.Tags
open scoped Classical MeasureTheory
variable {k : ℕ} {ι Γ L Y : Type}

open ProbabilityTheory
variable {σ : Perm ι}

def indices (h : Directions σ) (i : ι) : Equiv.Perm ℕ where
  toFun n := (σ (i,n)).2
  invFun n := (σ.symm (i,n)).2
  left_inv n := by
    dsimp only
    rw [show (i,(σ (i,n)).2) = σ (i,n) from Prod.ext (h (i,n)).symm rfl,
      σ.symm_apply_apply]
  right_inv n := by
    dsimp only
    rw [show (i,(σ.symm (i,n)).2) = σ.symm (i,n) from
      Prod.ext (Tags.inverse h (i,n)).symm rfl,σ.apply_symm_apply]

theorem permute_law {D : Type} [MeasurableSpace D] (μ : Measure D)
    [IsProbabilityMeasure μ] (e : Equiv.Perm ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun z n => z (e n)) =
      Measure.infinitePi (fun _ : ℕ => μ) := by
  have he : (fun z : ℕ → D => fun n => z (e n)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => D) e.symm) := by
    funext z n
    obtain ⟨m,rfl⟩ := e.symm.surjective n
    rw [MeasurableEquiv.piCongrLeft_apply_apply,e.apply_symm_apply]
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => μ) e.symm

variable (X : ι → Type) [∀ i, MeasurableSpace (X i)]

def permute (σ : Perm ι) (z : Options X) : Options X :=
  fun i n => z i (σ (i,n)).2

theorem measurable_permute (σ : Perm ι) : Measurable (permute X σ) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun n =>
    (measurable_pi_apply (σ (i,n)).2).comp (measurable_pi_apply i)

variable [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

theorem invariant (h : Directions σ) : (draw X).map (permute X σ) = draw X := by
  unfold draw permute
  rw [Measure.infinitePi_map_pi (X := fun i => ℕ → X i)
    (μ := fun i => Measure.infinitePi fun _ : ℕ => uniformOn (univ : Set (X i)))
    (Y := fun i => ℕ → X i) (f := fun i z n => z (σ (i,n)).2)
    (fun i => measurable_pi_iff.mpr fun n => measurable_pi_apply _)]
  exact congrArg Measure.infinitePi (funext fun i => permute_law (uniformOn _) (indices h i))

end MRField.Arrays
#print axioms MRField.Arrays.invariant
