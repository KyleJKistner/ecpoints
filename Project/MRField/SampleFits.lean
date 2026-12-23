import MRField.SampleUniform
import MRField.PieceLedger

/-! # Realizing an arbitrary seen face by a punctured box with a constant spare coordinate -/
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

variable {k : Type} [Field k] [NumberField k] {p m t l M n d B q R : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (ht : t ≤ m) (hn : 1 < p^(m+1)) (menu : Fin l → Menu K (p^(m+1)))
open MRScout.Orientation
variable {I : Type} (P : I → Bool → QADuality.Piece A p t)
  (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → Trace A p t)
  (j₀ : Fin l) (ref : F.Vertex) (C₀ : Pointers F ht hn menu)
local notation "V₀" => Sample F hn menu
local notation "u₀" => unmarkAll F hn menu
local notation "τ₀" => traceInertia F ht hn menu C₀
local notation "dc" => QAInterp.width A p l R

open MRField.Arrays
def high (H : Finset (Fin l)) (i : Fin l) : Fin 2 := if i ∈ H then 1 else 0

variable (Z : Sampling.Uniform.Grid (Sample F hn menu) 2)
    (H : Finset (Fin l)) {j : Fin l} {w : I}
local notation "Y₀" => unmarkGrid F hn menu Z
local notation "st" => stain F ht hn menu P label value j₀ ref C₀ B n R q
local notation "χZ" => fun z => F.χ (u₀ z)
local notation "zero₀" => (fun _ : Fin l => (0 : Fin 2))
local notation "π" => Coeff.pi p t

theorem narrow (S : Finset (Fin l)) :
    (fun i => Z i (vertex zero₀ (high H) S i)) = Sequence.node Z (S ∩ H) := by
  funext i
  by_cases hi : i ∈ S <;> by_cases hi' : i ∈ H <;> simp [QAInterp.vertex,high,Sequence.node,hi,hi']

theorem fit_box
    (rule : LabelRule P label value m)
    (clean : ∀ v ∉ s.S, Ambient.Good A p v.resPrime)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (limited : Ambient.limited A p t (m+1) B R (χZ (Sequence.node Z ∅)))
    (tag : label (χZ (Sequence.node Z ∅)) = some w)
    (same : ∀ S ⊆ H, st (Sequence.node Z S) = st (Sequence.node Z ∅))
    (out : j ∉ H) (prec : #(insert j H) ≤ n)
    (side : Bool) (c₀ : (P w side).lattice) (h₀ : ℕ) :
    FinitePair.Fits π h₀ (fun g => (P w side).representation g)
      (fun z => adjusted (P w side) side c₀ m B (χZ z)) H Z := by
  obtain ⟨E,ok,eq⟩ := extend_marks F ht hn menu C₀ Z apart
  have empty := narrow F hn menu Z H ∅
  rw [empty_inter] at empty
  have mono (S : Finset (Fin l)) (_ : S ⊂ insert j H) :
      st (fun i => Z i (vertex zero₀ (high H) S i)) =
      st (fun i => Z i (vertex zero₀ (high H) ∅ i)) := by
    rw [narrow,empty]
    exact same _ inter_subset_right
  rw [← empty] at limited tag
  obtain ⟨T⟩ := sample_table F ht hn menu P label value j₀ ref C₀ Z eq rule clean
    limited ok apart (w := w) tag
    mono out prec side c₀
  have sub : H ⊂ insert j H := ssubset_insert out
  refine ⟨T.cut.raw,piece_equation T.cut sub h₀,?_⟩
  intro S hs
  refine piece_coefficient T.cut (fun z => F.χ (u₀ z)) S _ _ (Finset.ssubset_of_subset_of_ssubset hs sub) ?_
  intro I hi
  rw [FinitePair.box_node Z hi]
  have eq₀ := narrow F hn menu Z H I
  rw [inter_eq_left.mpr (hi.trans hs)] at eq₀
  rw [← eq₀]
  rfl

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.narrow
#print axioms MRField.ChangeLattice.fit_box
