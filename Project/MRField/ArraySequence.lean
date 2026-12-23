import MRField.ArrayOutput
import MRChecks.FromArrays

/-!
# Laws on a sequence of changing option sets
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Arrays
open Set Filter MeasureTheory Topology
open MRChecks MRChecks.Relabel MRChecks.Tags
open scoped Classical MeasureTheory
variable {k : ℕ} {ι Γ L Y : Type}

open Sampling ArrayLaw
variable {ε : ℝ} {colors : ℕ}

structure Sequence (k : ℕ) (ε : ℝ) where
  X : ℕ → Fin k → Type
  finite : ∀ d i, Finite (X d i)
  available : ∀ d i, Nonempty (X d i)
  event : ∀ d, (∀ i, X d i) → Prop
  dense : ∀ d, Uniform.Dense ε (event d)

namespace Sequence
variable (T : Sequence k ε)

abbrev Program (Γ L : Type) := ∀ d, Marking (T.X d) Γ L

instance count (d : ℕ) (i : Fin k) : Fintype (T.X d i) :=
  @Fintype.ofFinite _ (T.finite d i)
instance nonempty (d : ℕ) (i : Fin k) : Nonempty (T.X d i) := T.available d i
instance discrete (d : ℕ) (i : Fin k) : MeasurableSpace (T.X d i) := ⊤
instance atoms (d : ℕ) (i : Fin k) : MeasurableSingletonClass (T.X d i) :=
  ⟨fun _ => trivial⟩

variable [Fintype Γ] [Fintype L] (m : T.Program Γ L)
    (palette : Γ → Fin k → Fin colors)

def law (d : ℕ) : ProbabilityMeasure (Records k Γ L) :=
  ((m d).rules (T.event d)).law

theorem symmetric : Symmetric (description (L := L) palette) (T.law m) atTop :=
  fun _ h => Eventually.of_forall fun d => (m d).stable (T.event d) palette h

theorem keeps (x : Vertex (Fin k)) (d : ℕ) :
    ε < (T.law m d : Measure (Records k Γ L)).real ((description (L := L) palette).B x) :=
  (m d).keeps (T.event d) palette (T.dense d) x

theorem limit :
    ∃ g : Filter ℕ, g.NeBot ∧ g ≤ atTop ∧
      ∃ θ : ProbabilityMeasure (Records k Γ L), Tendsto (T.law m) g (𝓝 θ) := by
  obtain ⟨g,hg,le,_,θ,lim⟩ := MRChecks.Compact.obtain_limit (T.law m)
    (f := atTop) (R := fun _ => True) (Eventually.of_forall fun _ => trivial).frequently
  exact ⟨g,hg,le,θ,lim⟩

theorem lower {g : Filter ℕ} [g.NeBot] {θ : ProbabilityMeasure (Records k Γ L)}
    (lim : Tendsto (T.law m) g (𝓝 θ)) (x : Vertex (Fin k)) :
    ε ≤ (θ : Measure (Records k Γ L)).real ((description (L := L) palette).B x) :=
  ge_of_tendsto (MRChecks.Compact.mass lim ((description (L := L) palette).closed x))
    (Eventually.of_forall fun d => (T.keeps m palette x d).le)

end Sequence
end MRField.Arrays
#print axioms MRField.Arrays.Sequence.limit
#print axioms MRField.Arrays.Sequence.lower
