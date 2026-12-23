import MRField.RecordLaw

/-!
# Recording the event, a finite coloring, face values and additional tests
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

structure Output (Γ L : Type) where
  color : Option Γ
  value : L
  bit : Bool
deriving Fintype

instance : TopologicalSpace (Output Γ L) := ⊥
instance : DiscreteTopology (Output Γ L) := ⟨rfl⟩
instance : MeasurableSpace (Output Γ L) := borel _
instance : BorelSpace (Output Γ L) := ⟨rfl⟩

abbrev Records (k : ℕ) (Γ L : Type) := Space (Fin k) (Output Γ L)

variable {X : ι → Type}

structure Marking (X : ι → Type) (Γ L : Type) where
  paint : (∀ i, X i) → Γ
  blank : L
  value : ∀ H : Finset ι, (∀ i, X i) → (∀ i : H, X i.val) → L
  test : ℕ → List (Sigma X) → Bool

def Marking.rules (m : Marking X Γ L) (B : (∀ i, X i) → Prop) :
    Rules X (Output Γ L) where
  vertex z := ⟨if B z then some (m.paint z) else none,m.blank,false⟩
  box H z a := ⟨none,m.value H z a,false⟩
  extra n t := ⟨none,m.blank,m.test n t⟩

theorem Marking.target (m : Marking X Γ L) (B : (∀ i, X i) → Prop)
    (z : ∀ i, X i) : ((m.rules B).vertex z).color ≠ none ↔ B z := by
  simp [rules]

variable [Fintype Γ] [Fintype L] {colors : ℕ}

def description (palette : Γ → Fin k → Fin colors) :
    ArrayLaw.Shape (Records k Γ L) k colors :=
  shape Output.color Output.value palette

variable {D : Fin k → Type} (m : Marking D Γ L) (B : (∀ i, D i) → Prop)
  [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)]
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  (palette : Γ → Fin k → Fin colors)

theorem Marking.keeps {ε : ℝ} (h : Uniform.Dense ε B) (x : Vertex (Fin k)) :
    ε < ((m.rules B).law : Measure (Records k Γ L)).real
      ((description (L := L) palette).B x) := by
  have e : (fun z => ((m.rules B).vertex z).color ≠ none) = B :=
    funext fun z => propext (m.target B z)
  apply (m.rules B).positive x (P := fun w => w.color ≠ none)
  exact e.symm ▸ h

theorem Marking.stable {σ : Perm (Fin k)} (h : Directions σ) :
    (m.rules B).law.map ((description (L := L) palette).act σ) = (m.rules B).law :=
  (m.rules B).symmetric h

end MRField.Arrays
#print axioms MRField.Arrays.Marking.keeps
#print axioms MRField.Arrays.Marking.stable
