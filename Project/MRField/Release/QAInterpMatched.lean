import MRField.Release.QAInterpLabelRule

/-! A single label and two normalized tables for all proper vertices and all shifts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6400
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)

variable {A} {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (E : ByOption F)
  {I : Type} {label : Character k → Option I}
  {value : Character k → Bool → SAV.GK k → Trace A p t}

  {parts : I → Bool → QADuality.Piece A p t} (rule : LabelRule parts label value m)
variable {F j ht ref E} {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)}
    (L : LabeledFaces F j ht ref E label value Y u v J' n d)
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "τ" => atMarks (patch (tameMarks k) F E Y) F Y
local notation "ls" => panelLists F j ht ref d
local notation "χ₀" => fun S => F.χ (F.corner Y (vertex u v S))
include rule L

theorem LabeledFaces.matched : ∃ i, ∀ S ⊂ D, label (χ₀ S) = some i := by
  obtain ⟨i,hi⟩ := rule.present _ ((F.favorable_iff _).mp L.origin).2
  exact ⟨i,fun S hs => (congrArg Prod.fst (L.equal S hs)).trans hi⟩

theorem LabeledFaces.paired_cuts (odd : Odd p) (reserve : exceptions A p ⊆ s.S)
    (bound : ComparisonBound F j ht d) (ok : NormalOptions F ht E) :
    ∃ i, (∀ S ⊂ D, label (χ₀ S) = some i) ∧
      ∀ b, ∀ c₀ : (parts i b).lattice, Nonempty (PieceTable F j ht E Y u v J' b (parts i b) c₀ n) := by
  obtain ⟨i,hi⟩ := L.matched rule
  refine ⟨i,hi,fun b c₀ => piece_cut F j ht E Y u v J' b (parts i b) c₀ ref
    odd reserve bound ok L.apart L.out L.prec (fun S hs => rule.active _ _ (hi S hs) b) ?_⟩
  intro H hh S hs T ht'
  exact rule.read τ ls (hi S (Finset.ssubset_of_subset_of_ssubset hs hh))
    (L.recorded H hh S hs T ht') b

end QAInterp
#print axioms QAInterp.LabeledFaces.matched
#print axioms QAInterp.LabeledFaces.paired_cuts
