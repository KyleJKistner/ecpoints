import MRField.Release.QAProbeLedgerOccurs
import MRField.Release.QAProbeLedgerZero
import MRField.SampleUniform

/-! Proper marked boxes with one fixed paint supply both scaled
cuts and the two simultaneous choices of the offset at every
direction carrying the selected shade. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200
namespace QAProbe.Ledger
open MRField MRField.Sampling MRField.Phase QAInterp MRField.ChangeLattice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical
open QAProbe.Native QAProbe.Panel MRChecks.Power
attribute [local instance 5000] pieceAdd pieceModule

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event) {Λ : Type} {W : Plan p l Λ}

local notation "π" => Coeff.pi p t
open MRField.Sampling.Series.Window
variable {I : Type} {q n B : ℕ} (P : I → Bool → QADuality.Piece A p t)
    {w : I} (d : trials P l q n B w) (T : d.Test p)
local notation "D₀" => modules P l q n w
local notation "c₀" => offset (P w) q d.c false
local notation "c₁" => offset (P w) q d.c true

variable {M N R : ℕ} (ht : t ≤ m) (hn : 1 < p^(m+1)) (menu : Fin l → Menu K (p^(m+1)))
    (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → Trace A p t)
    (j₀ : Fin l) (ref : F.Vertex) (C₀ : Pointers F ht hn menu)
    (Z : Sampling.Uniform.Grid (Sample F hn menu) M) {E : ByOption F}
    (eq : ∀ j a, E j (ChangeLattice.plain F hn menu j (Z j a)) = (C₀ j (Z j a)).D)
    {j : Fin l} {u v : Fin l → Fin M} {J' : Finset (Fin l)}

local notation "Y₀" => unmarkGrid F hn menu Z
local notation "u₀" => unmarkAll F hn menu
local notation "st" => stain F ht hn menu P label value j₀ ref C₀ B N R q
local notation "D" => insert j J'
local notation "atZ" => fun S => fun i => Z i (QAInterp.vertex u v S i)
local notation "z₀" => fun i => Z i (u i)

include eq in
theorem tables
    (rule : LabelRule P label value m)
    (clean : ∀ x ∉ s.S, Ambient.Good A p x.resPrime)
    (limited : Ambient.limited A p t (m+1) B R (F.χ (u₀ (atZ ∅))))
    (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (tag : label (F.χ (u₀ (atZ ∅))) = some w)
    (same : ∀ S ⊂ D, st (atZ S) = st (atZ ∅))
    (out : j ∉ J') (prec : #D ≤ N) : Nonempty (Tables F P d j ht E Y₀ u v J' N) := by
  obtain ⟨X⟩ := sample_table F ht hn menu P label value j₀ ref C₀ Z eq rule clean
    limited ok apart (w := w) tag same out prec false c₀
  obtain ⟨Y⟩ := sample_table F ht hn menu P label value j₀ ref C₀ Z eq rule clean
    limited ok apart (w := w) tag same out prec true c₁
  exact ⟨⟨X,Y⟩⟩

include eq in
theorem shade_at (tag : label (F.χ (u₀ z₀)) = some w) (i : Fin l)
    (color : (st z₀).2.2 i = d.c) (side : Bool) :
    selected F (P w side) side (offset (P w) q d.c side) B E N q (F.corner Y₀ u) i := by
  have hc := (shift_read F ht hn menu P label value j₀ ref C₀ z₀ tag B N R q i).symm.trans color
  rw [← hc,selected,offset_at]
  have e : E i (F.corner Y₀ u i) = (C₀ i (Z i (u i))).D := eq i (u i)
  rw [e]
  rfl

end QAProbe.Ledger
#print axioms QAProbe.Ledger.tables
#print axioms QAProbe.Ledger.shade_at
