import MRField.EqualProduct
import MRField.ArraySequence
import MRField.BlockLaw

/-!
# Enlarging each option by a finite set of auxiliary choices

The extra coordinates may be used in the phase records. They leave
the vertex density and all finite unpointed grid probabilities unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Arrays
open Set Filter MeasureTheory Topology
open MRChecks MRChecks.Relabel MRChecks.Tags
open scoped Classical MeasureTheory
variable {k : ℕ} {ι Γ L Y : Type}

open Sampling Sites
variable {ε : ℝ} {M : ℕ} {X : Type} [Fintype X]

structure Cover (X : Type) [Fintype X] where
  space : Type
  [finite : Fintype space]
  down : space → X
  factor : ℝ
  balanced : EqualMass down factor

attribute [instance] Cover.finite

variable (T : Sequence k ε)
abbrev Sequence.Decoration := ∀ d j, Cover (T.X d j)

namespace Sequence.Decoration
variable {T} (B : T.Decoration)

def forget (d : ℕ) (w : ∀ i, (B d i).space) (i : Fin k) := (B d i).down (w i)

def enlarge : Sequence k ε where
  X d i := (B d i).space
  finite _ _ := inferInstance
  available d i := by
    obtain ⟨w,_⟩ := (B d i).balanced.onto (T.available d i).some
    exact ⟨w⟩
  event d w := T.event d (B.forget d w)
  dense d := (EqualMass.pi (fun i => (B d i).balanced)).dense (T.dense d)

def lower (d : ℕ) (z : Options (B.enlarge.X d)) : Options (T.X d) :=
  fun i m => (B d i).down (z i m)

def grid (d : ℕ) (z : Uniform.Grid (B.enlarge.X d) M) : Uniform.Grid (T.X d) M :=
  fun i m => (B d i).down (z i m)

theorem preserves (d : ℕ) (P : Uniform.Grid (T.X d) M → Prop) :
    Uniform.prob (fun z => P (B.grid d z)) = Uniform.prob P := by
  have h (i : Fin k) : @EqualMass (B.enlarge.X d i) (T.X d i)
      (B.enlarge.count d i) _ (B d i).down (B d i).factor := by
    rw [Subsingleton.elim (B.enlarge.count d i) (B d i).finite]
    exact (B d i).balanced
  have step (i : Fin k) : EqualMass
      (fun (z : Fin M → B.enlarge.X d i) m => (B d i).down (z m))
      (∏ _ : Fin M, (B d i).factor) :=
    EqualMass.pi (U := fun _ : Fin M => B.enlarge.X d i) (Y := fun _ => T.X d i)
      (p := fun _ => (B d i).down) (r := fun _ => (B d i).factor) (fun _ => h i)
  have h' := EqualMass.pi (U := fun i => Fin M → B.enlarge.X d i)
    (Y := fun i => Fin M → T.X d i) (p := fun i z m => (B d i).down (z m))
    (r := fun i => ∏ _ : Fin M, (B d i).factor) step
  exact h'.expect (fun w => if P w then 1 else 0)

theorem grid_prob (d : ℕ) {f : Fin k → Fin M → ℕ}
    (hf : ∀ j, Function.Injective (f j)) (P : Uniform.Grid (T.X d) M → Prop) :
    (draw (B.enlarge.X d)).real {z | P (subgrid (T.X d) f (B.lower d z))} =
      (draw (T.X d)).real {z | P (subgrid (T.X d) f z)} :=
  (subgrid_prob (B.enlarge.X d) hf (fun z => P (B.grid d z))).trans
    ((B.preserves d P).trans (subgrid_prob (T.X d) hf P).symm)

end Sequence.Decoration
end MRField.Arrays
#print axioms MRField.Arrays.Sequence.Decoration.grid_prob
#print axioms MRField.Arrays.Sequence.Decoration.enlarge
