import MRField.Release.QAProbeLedgerSample

/-! The exposed shade of the candidate identifies both shifts at z
and at the last entries of the two pad lists. -/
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

private theorem last_same {L : List (Fin l)} {a b : Fin l} (ha : endsAt L a)
    (hb : endsAt L b) : a = b := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  have hh := congrArg List.reverse (hr.symm.trans hs)
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at hh
  exact hh.1

variable (view : d.View) (ink : ChangeLattice.Ink A p m t l N R q I)
theorem ends_color (color : ink.2.2 view.z = d.c) (norm : (∃ y b, MRChecks.Indexing.normal view.split y b ∧
  ink.2.2 view.z = ink.2.2 y ∧ ink.2.2 view.z = ink.2.2 b))
    (i : Fin l) (hi : i = view.z ∨ endsAt view.split.l i ∨ endsAt view.split.r i) :
    ink.2.2 i = d.c := by
  obtain ⟨y,b,⟨hy,hb⟩,ey,eb⟩ := norm
  rcases hi with rfl|hl|hr
  · exact color
  · rw [last_same hl hy,← ey,color]
  rw [last_same hr hb,← eb,color]

theorem tag_of_ink (tag : ink.2.1.1 = some w) (hz : st z₀ = ink) :
    label (F.χ (u₀ z₀)) = some w :=
  (congrArg (fun a : ChangeLattice.Ink A p m t l N R q I => a.2.1.1) hz).trans tag

include eq in
theorem ends_selected (tag : ink.2.1.1 = some w) (color : ink.2.2 view.z = d.c)
    (norm : (∃ y b, MRChecks.Indexing.normal view.split y b ∧
  ink.2.2 view.z = ink.2.2 y ∧ ink.2.2 view.z = ink.2.2 b)) (hz : st z₀ = ink)
    (i : Fin l) (hi : i = view.z ∨ endsAt view.split.l i ∨ endsAt view.split.r i)
    (side : Bool) :
    selected F (P w side) side (offset (P w) q d.c side) B E N q (F.corner Y₀ u) i := by
  have hl := tag_of_ink F P ht hn menu label value j₀ ref C₀ Z ink tag hz
  have hc : (st z₀).2.2 i = d.c :=
    (congrArg (fun a : ChangeLattice.Ink A p m t l N R q I => a.2.2 i) hz).trans
      (ends_color P d view ink color norm i hi)
  exact shade_at F P d ht hn menu label value j₀ ref C₀ Z eq hl i hc side

end QAProbe.Ledger
#print axioms QAProbe.Ledger.ends_color
#print axioms QAProbe.Ledger.tag_of_ink
#print axioms QAProbe.Ledger.ends_selected
