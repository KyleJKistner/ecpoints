import MRField.ArrayAction

/-!
# The record space as a shape for the array argument

The vertex label carries the event bit by being present or absent.
The palette also specifies the direction labels used for the block
argument. The face alphabet is common to all the experiments.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Arrays
open Set Filter MeasureTheory Topology
open MRChecks MRChecks.Relabel MRChecks.Tags
open scoped Classical MeasureTheory
variable {k : ℕ} {ι Γ L Y : Type}

variable [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [Finite Y] [Fintype Γ] [Finite L] {colors : ℕ}

def shape (code : Y → Option Γ) (flag : Y → L) (palette : Γ → Fin k → Fin colors) :
    ArrayLaw.Shape (Space (Fin k) Y) k colors where
  C := tests (Fin k) Y
  gen := generated
  clopen _ _ h := h.1
  act := action
  cont σ h := by rw [action_eq h]; exact continuous_read σ
  basic σ h I E e := by rw [action_eq h]; exact transport h e
  back σ h I E e := by rw [symm_eq h]; exact transport (Tags.inverse h) e
  B x := {ω | code (ω (cell x)) ≠ none}
  closed x := (coordinate (cell x) {v | code v ≠ none}).1
  target σ h x := by rw [action_eq h]; rfl
  Γ := Γ
  code i x := {ω | code (ω (cell x)) = some i}
  piece i x := (coordinate (cell x) {v | code v = some i}).1
  color σ h i x := by rw [action_eq h]; rfl
  cover x := by
    intro ω h
    change code (ω (cell x)) ≠ none at h
    cases e : code (ω (cell x)) with
    | none => exact (h e).elim
    | some i => exact mem_iUnion.mpr ⟨i,e⟩
  palette := palette
  L := L
  flag H x a ω := flag (ω (face H x a))

variable (code : Y → Option Γ) (flag : Y → L) (palette : Γ → Fin k → Fin colors)

theorem flag_piece (H : Finset (Fin k)) (x a : Vertex (Fin k)) (v : L) :
    {ω | (shape code flag palette).flag H x a ω = v} ∈
      tests (Fin k) Y (used (face H x a)) :=
  coordinate _ {y | flag y = v}

theorem flag_move {σ : Perm (Fin k)} (h : Directions σ) (H : Finset (Fin k))
    (x a : Vertex (Fin k)) (ω : Space (Fin k) Y) :
    (shape code flag palette).flag H x a ((shape code flag palette).act σ ω) =
      (shape code flag palette).flag H (move σ x) (move σ a) ω := by
  change flag (action σ ω (face H x a)) = _
  rw [action_eq h]
  rfl

end MRField.Arrays
#print axioms MRField.Arrays.shape
