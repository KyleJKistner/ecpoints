import MRField.SampleUniform
import MRField.PieceLedger
import MRField.Adjusted

/-! For a punctured sampled panel, the actual proper faces in the
PieceLedger are the two scaled cuts of SampleUniform, at the same
Galois argument. The input pairs may come from any two columns of
each row, with no spare coordinate and no upper cochain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8600
namespace QAInterp.Sampled
open QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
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
open MRScout.Orientation MRField.ChangeLattice MRField.Arrays
variable {I : Type} (P : I → Bool → QADuality.Piece A p t)
section
variable {X : Fin l → Type} (Z : Sampling.Uniform.Grid X M) (u v : Fin l → Fin M)

def binaryGrid : Sampling.Uniform.Grid X 2 :=
  fun i a => Z i (if a = 1 then v i else u i)

theorem binary_node (S : Finset (Fin l)) :
    Sequence.node (binaryGrid Z u v) S = fun i => Z i (QAInterp.vertex u v S i) := by
  funext i
  by_cases hi : i ∈ S <;> simp [Sequence.node,binaryGrid,QAInterp.vertex,hi]
end

variable (Z : Sampling.Uniform.Grid (Sample F hn menu) M) {E : ByOption F}
    {j : Fin l} {u v : Fin l → Fin M} {J' : Finset (Fin l)} {w : I}
    (a₀ : Fin (shadeCount A p q))
    (X : ScaledTable F j ht E (unmarkGrid F hn menu Z) u v J' false
      (P w false) (offset (P w) q a₀ false) B n)
    (Y : ScaledTable F j ht E (unmarkGrid F hn menu Z) u v J' true
      (P w true) (offset (P w) q a₀ true) B n)
    {Γ : Type} (paint : (∀ i, Sample F hn menu i) → Γ)
    (test : ℕ → List (Sigma (Sample F hn menu)) → Bool)
local notation "χ" => fun z => F.χ (unmarkAll F hn menu z)
local notation "box" => binaryGrid Z u v
local notation "entry" => register P χ paint test m B q d
local notation "ledger" => modules P l q d w
local notation "D" => insert j J'

theorem record_pair (S : Finset (Fin l)) (hs : S ⊂ D) :
    (ledger).pairs a₀ S (Sequence.faceValue entry box S) =
      FinitePair.decode (FinitePair.encode (Coeff.pi p t) d
        (fun g => X.cut.raw g S) (fun g => Y.cut.raw g S)) := by
  have := (P w false).finite d
  have := (P w true).finite d
  refine FinitePair.record_on
    (M := fun i => ↥(P i false).lattice) (N := fun i => ↥(P i true).lattice)
    w (readings P χ m B q false) (readings P χ m B q true)
    paint test a₀ box S _ _ ?_ ?_
  · refine piece_coefficient X.cut χ S _ _ hs ?_
    intro L hl
    rw [FinitePair.box_node box hl,binary_node]
    rfl
  refine piece_coefficient Y.cut χ S _ _ hs ?_
  intro L hl
  rw [FinitePair.box_node box hl,binary_node]
  rfl

theorem paired_records (tabs : MRChecks.Scored.Table l (Alphabet P q d))
    (dirs : Set (Fin l))
    (sub : ∀ S ⊂ D, ↑S ⊆ dirs)
    (seen : ∀ S ⊂ D, Sequence.faceValue entry box S ∈ tabs S) :
    ∀ S ⊂ D, ∃ z, (ledger).Occurs tabs a₀ dirs S z
      (fun g => X.cut.raw g S) (fun g => Y.cut.raw g S) :=
  fun S hs => ⟨_,sub S hs,seen S hs,record_pair F ht hn menu P Z a₀ X Y paint test S hs⟩

end QAInterp.Sampled
#print axioms QAInterp.Sampled.binary_node
#print axioms QAInterp.Sampled.record_pair
#print axioms QAInterp.Sampled.paired_records
