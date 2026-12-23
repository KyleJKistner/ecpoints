import MRField.Release.QAInterpSampleRecords

/-! Identify the two marks of SampleUniform with the selected sample
prolongations, and identify the normalized shift with its stored shade.
No choice of a new lift at a sampled prime is needed. -/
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
  (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → Trace A p t)
  (j₀ : Fin l) (ref : F.Vertex) (C₀ : Pointers F ht hn menu)
local notation "π" => Coeff.pi p t

def sampleMark (i : Fin l) (z : Sample F hn menu i) : SAV.GK k :=
  (C₀ i z).D.τ (F.prime (plain F hn menu i z))

abbrev selectedPlace (i : Fin l) (z : Sample F hn menu i) :=
  QACorner.point (C₀ i z).selection.point

theorem sample_inertia (i : Fin l) (z : Sample F hn menu i) :
    ∃ a : QACorner.Point.group k (selectedPlace F ht hn menu C₀ i z),
      a.val ∈ Arith.Local.inertia (selectedPlace F ht hn menu C₀ i z).1.val ∧
        QACorner.Point.map k (selectedPlace F ht hn menu C₀ i z) a = sampleMark F ht hn menu C₀ i z := by
  unfold selectedPlace
  rw [← (C₀ i z).eq]
  exact (C₀ i z).D.chosen_lift _

variable (Z : Sampling.Uniform.Grid (Sample F hn menu) M) {E : ByOption F}
    (eq : ∀ i a, E i (plain F hn menu i (Z i a)) = (C₀ i (Z i a)).D)
    (apart : ∀ i, Function.Injective (F.prime ∘ unmarkGrid F hn menu Z i))
    {j : Fin l} (u : Fin l → Fin M) {v : Fin l → Fin M} {J' : Finset (Fin l)} {w : I}
local notation "Y₀" => unmarkGrid F hn menu Z
local notation "low" => (fun i => Z i (u i))
local notation "χ₀" => F.χ (unmarkAll F hn menu low)
local notation "mark" => sampleMark F ht hn menu C₀
local notation "τ" => atMarks (patch (tameMarks k) F E Y₀) F Y₀
local notation "st" => stain F ht hn menu P label value j₀ ref C₀ B n R q

include eq apart in
theorem patched (i : Fin l) (a : Fin M) : τ i a = mark i (Z i a) := by
  refine (patch_tau (tameMarks k) F E Y₀ apart i a).trans ?_
  change (E i (plain F hn menu i (Z i a))).τ _ = _
  rw [eq]
  rfl

def sampleDigit (B n : ℕ) (D : QADuality.Piece A p t) (side : Bool) (i : Fin l) :
    Dig π n ↥D.lattice :=
  Submodule.Quotient.mk (π^B • D.value m side χ₀ (mark i (Z i (u i))))

include eq apart in
theorem marked {D : QADuality.Piece A p t} {side : Bool} {c₀ : D.lattice}
    (T : ScaledTable F j ht E Y₀ u v J' side D c₀ B n) (i : Fin l) (a : Fin M) :
    T.cut.Marked i a (mark i (Z i a)) (sampleDigit F ht hn menu C₀ Z u B n D side i) := by
  have h := T.marked i a
  have he : QAInterp.vertex u v ∅ = u := funext fun i => by simp [QAInterp.vertex]
  rw [patched F ht hn menu C₀ Z eq apart i a,
    patched F ht hn menu C₀ Z eq apart i (u i),QADuality.Piece.values,he] at h
  exact h

theorem normalized (tag : label χ₀ = some w)
    (i : Fin l) (side : Bool) :
    offset (P w) q ((st low).2.2 i) side = multiplier p t side •
      representative (truncate q (sampleDigit F ht hn menu C₀ Z u B n (P w side) side i)) := by
  rw [shift_read F ht hn menu P label value j₀ ref C₀ low tag B n R q i]
  exact offset_at (P w) m B n q _ _ side

end QAInterp.Sampled
#print axioms QAInterp.Sampled.sample_inertia
#print axioms QAInterp.Sampled.patched
#print axioms QAInterp.Sampled.sampleDigit
#print axioms QAInterp.Sampled.marked
#print axioms QAInterp.Sampled.normalized
