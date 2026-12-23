import MRField.Release.QAInterpActiveGrid

/-! Interpolation in the saturated lattice of a selected constituent. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8600
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (E : ByOption F)
  (Y : F.Matrix M) (u v : Fin l → Fin M) (J' : Finset (Fin l)) (side : Bool)
  (P : QADuality.Piece A p t) (c₀ : P.lattice)
local notation "G₀" => matrixGrid F j ht Y
local notation "D" => insert j J'
local notation "π" => Coeff.pi p t
local notation "D₀" => patch (tameMarks k) F E Y
local notation "τ" => atMarks D₀ F Y
local notation "X" => P.values side G₀ u v

structure PieceTable (n : ℕ) where
  active : ∀ S ⊂ insert j J', P.Active m side ((matrixGrid F j ht Y).χ (vertex u v S))
  cut : Cut (matrixGrid F j ht Y) u v side P.representation
    (P.values side (matrixGrid F j ht Y) u v) c₀ j J'
  marked : ∀ i a, cut.Marked i a (τ i a)
    (Submodule.Quotient.mk (X ∅ (τ i (u i))) : Dig π n P.lattice)

theorem piece_cut (ref : F.Vertex) (odd : Odd p) (reserve : exceptions A p ⊆ s.S)
    (bound : ComparisonBound F j ht d) (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (out : j ∉ J') (prec : #D ≤ n)
    (active : ∀ S ⊂ D, P.Active m side ((G₀).χ (vertex u v S)))
    (mono : ∀ H ⊂ D, Mono π τ (panelLists F j ht ref d side) u v H X n) :
    Nonempty (PieceTable F j ht E Y u v J' side P c₀ n) := by
  obtain ⟨quiet,lists⟩ := prepared F j ht ref E Y odd reserve bound ok
  obtain ⟨⟨T⟩,absent⟩ :=
    active_grid P G₀ u v side j J' c₀ (support D₀ F) (fixedAction F j ht ref side)
      (awayTests D₀ F) τ (panelLists F j ht ref d side) out prec active mono (lists side)
      (fun S _ => panel_local D₀ F j ht ref side quiet Y apart u v S)
  exact ⟨⟨active,T,mark_from_panel F j ht E Y u v J' side T ((contains_bad A p).trans reserve)
    ok apart P.lattice.subtype Subtype.val_injective (fun _ _ => rfl)
    (panelLists F j ht ref d side) mono absent⟩⟩

namespace PieceTable
variable {F j ht E Y u v J' side P c₀}
  (Z : PieceTable F j ht E Y u v J' side P c₀ n)

theorem onTrace : Z.cut.OnTrace P.lattice.subtype := active_on_trace P Z.active Z.cut

theorem continuous : Z.cut.facets.continuous := Z.onTrace.continuous

theorem primitive : ∃ g, Z.cut.raw g ∅ ∉ multiples π 2 P.lattice := by
  have sub : (∅ : Finset (Fin l)) ⊂ D :=
    Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _,(insert_ne_empty _ _).symm⟩
  obtain ⟨g,hg⟩ := active_primitive P Z.active c₀ ∅ sub
  have he := Z.cut.read g ∅ sub
  simp only [eval,powerset_empty,sum_singleton,card_empty,pow_zero,one_smul] at he
  exact ⟨g,he.symm ▸ hg⟩

end PieceTable
end QAInterp
#print axioms QAInterp.piece_cut
#print axioms QAInterp.PieceTable.onTrace
#print axioms QAInterp.PieceTable.continuous
#print axioms QAInterp.PieceTable.primitive
