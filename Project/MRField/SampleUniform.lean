import MRField.SamplePaint
import MRField.ScaledPieceTable

/-! # Matching labels give both scaled cuts on each punctured box -/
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
variable (Z : Sampling.Uniform.Grid (Sample F hn menu) M) {E : ByOption F}
  (eq : ∀ j a, E j (plain F hn menu j (Z j a)) = (C₀ j (Z j a)).D)
  {j : Fin l} {u v : Fin l → Fin M} {J' : Finset (Fin l)} {w : I}
local notation "Y₀" => unmarkGrid F hn menu Z
local notation "atZ" => fun S => fun i => Z i (vertex u v S i)
local notation "χ₀" => fun S => F.χ (u₀ (atZ S))
local notation "st" => stain F ht hn menu P label value j₀ ref C₀ B n R q
local notation "D" => insert j J'

include eq in
theorem uniform_stain
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (tag : label (χ₀ ∅) = some w)
    (same : ∀ S ⊂ D, st (atZ S) = st (atZ ∅)) :
    UniformRead (F := F) (j := j) (ht := ht) (ref := ref) (E := E)
      (label := label) (value := value) (Y := Y₀) (u := u) (v := v) (J' := J') B n dc w := by
  refine ⟨apart,tag,?_⟩
  intro S hs
  rw [← stamp_read F ht hn menu P label value j₀ ref C₀ B n R q Z eq _ j ref,
      ← stamp_read F ht hn menu P label value j₀ ref C₀ B n R q Z eq _ j ref]
  exact congrArg (fun a => a.2.1) (same S hs)

include eq in
theorem sample_table
    (rule : LabelRule P label value m)
    (clean : ∀ v ∉ s.S, Ambient.Good A p v.resPrime)
    (limited : Ambient.limited A p t (m+1) B R (χ₀ ∅))
    (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (tag : label (χ₀ ∅) = some w)
    (same : ∀ S ⊂ D, st (atZ S) = st (atZ ∅))
    (out : j ∉ J') (prec : #D ≤ n)
    (side : Bool) (c₀ : (P w side).lattice) :
    Nonempty (ScaledTable F j ht E Y₀ u v J' side (P w side) c₀ B n) := by
  have L := uniform_stain F ht hn menu P label value j₀ ref C₀ Z eq apart tag same
  exact scaled_table F j ht E Y₀ u v J' side (P w side) c₀ ref _ clean limited ok apart out prec
    (fun S h => rule.active _ w (L.same S h) side)
    (fun H h => L.reads rule side H h)

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.uniform_stain
#print axioms MRField.ChangeLattice.sample_table
