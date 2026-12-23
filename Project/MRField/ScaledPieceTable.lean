import MRField.PieceCarry
import MRField.ScalePrimitive
import MRField.PanelLists
import MRField.Release.QAInterpPieceTable

/-! # From the residual bound to marked punctured tables, uniformly for every constituent -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8600
namespace MRField.ChangeLattice
open QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d B R : ℕ}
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


theorem reserve_bad (clean : ∀ w ∉ s.S, Ambient.Good A p w.resPrime) : bad A p ⊆ s.S := by
  intro w hw
  have hn := (finite_bad A p).mem_toFinset.mp hw
  by_contra hx
  apply hn
  intro ι g hg
  exact Ambient.on_inertia ι (clean w hx) g ⟨_,hg,(Arch.group k).symm_apply_apply g⟩

structure ScaledTable (B n : ℕ) where
  active : ∀ S ⊂ insert j J', P.Active m side ((matrixGrid F j ht Y).χ (vertex u v S))
  cut : Cut (matrixGrid F j ht Y) u v side P.representation
    (fun S => (Coeff.pi p t)^B • P.values side (matrixGrid F j ht Y) u v S) c₀ j J'
  marked : ∀ i a, cut.Marked i a (τ i a)
    (Submodule.Quotient.mk (π^B • X ∅ (τ i (u i))) : Dig π n P.lattice)

theorem scaled_table (ref w : F.Vertex)
    (clean : ∀ v ∉ s.S, Ambient.Good A p v.resPrime)
    (limited : Ambient.limited A p t (m+1) B R (F.χ w)) (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (out : j ∉ J') (prec : #D ≤ n)
    (active : ∀ S ⊂ D, P.Active m side ((G₀).χ (vertex u v S)))
    (mono : ∀ H ⊂ D, QAInterp.Mono π τ (picked F j ht ref side B (QAInterp.width A p l R)) u v H X n) :
    Nonempty (ScaledTable F j ht E Y u v J' side P c₀ B n) := by
  obtain ⟨N,det⟩ := picked_patch F j ht ref side w limited clean E ok Y
  have reserve := reserve_bad clean
  have quiet := panel_quiet A D₀ F reserve
  let list := picked F j ht ref side B (QAInterp.width A p l R)
  obtain ⟨⟨T⟩,absent⟩ :=
    piece_return P G₀ u v side j J' c₀ (QAInterp.support D₀ F) (fixedAction F j ht ref side)
      (awayTests D₀ F) τ list N out prec active mono det
      (fun S _ => panel_local D₀ F j ht ref side quiet Y apart u v S)
  exact ⟨⟨active,T,mark_from_panel F j ht E Y u v J' side T reserve
    ok apart P.lattice.subtype Subtype.val_injective (fun _ _ => rfl) list
    (fun H hh => scale_mono (b := B) P G₀ u v side τ list (mono H hh)) absent⟩⟩

namespace ScaledTable
variable {F j ht E Y u v J' side P c₀}
  (Z : ScaledTable F j ht E Y u v J' side P c₀ B n)

theorem onTrace : Z.cut.OnTrace P.lattice.subtype := scaled_on_trace P Z.active Z.cut

theorem continuous : Z.cut.facets.continuous := Z.onTrace.continuous

theorem primitive : ∃ g, Z.cut.raw g ∅ ∉ multiples π (B+2) P.lattice :=
  scaled_primitive P Z.active Z.cut

end ScaledTable
end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.reserve_bad
#print axioms MRField.ChangeLattice.scaled_table
#print axioms MRField.ChangeLattice.ScaledTable.onTrace
#print axioms MRField.ChangeLattice.ScaledTable.continuous
#print axioms MRField.ChangeLattice.ScaledTable.primitive
