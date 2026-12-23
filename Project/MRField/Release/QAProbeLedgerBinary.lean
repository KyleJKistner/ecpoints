import MRField.Release.QAProbeLedgerTwo
import MRField.Release.QAProbeLedgerStencil
import MRField.Release.QAProbeLedgerShade

/-! Obtain both pairs of integral interpolation cuts and the marked
shift from the actual binary sample. Regularity of the two global
pairs only uses stains at available vertices. -/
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
open MRChecks.Relabel MRField.Arrays QAProbe.Record QAProbe.ReadingPlan
open MRChecks.Tags MRChecks.ReadStep MRChecks.Predicate MRChecks.Patterns MeasureTheory
open scoped MeasureTheory

local notation "Γ₀" => ChangeLattice.Ink A p m t l N R q I
local notation "Λ₀" => Alphabet P q n
local notation "X₀" => Sample F hn menu
variable (view : d.View)
local notation "W₀" => view.plan T
variable
    [Fintype (ChangeLattice.Ink A p m t l N R q I)] [Fintype (Alphabet P q n)]
    {q₀ u : MRChecks.Tags.Vertex (Fin l)} {I₀ : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l (ChangeLattice.Ink A p m t l N R q I) (Alphabet P q n))}
    {A' : MRChecks.Tags.Action (tests _ _)
      (θ : Measure (Records l (ChangeLattice.Ink A p m t l N R q I) (Alphabet P q n)))}
    {E' : MRChecks.Predicate.Family (Fin l) (Records l (ChangeLattice.Ink A p m t l N R q I) (Alphabet P q n))}
    {cut : MRChecks.Patterns.Cut A' q₀ E'} (fr : Frame cut.aux q₀ view.K)
    (ink : ChangeLattice.Ink A p m t l N R q I)
    (test : ℕ → List (Sigma (Sample F hn menu)) → Bool)
    (event₀ : (∀ i, Sample F hn menu i) → Prop)
    (draws : Options (Sample F hn menu))
local notation "Z" => Ink.grid₂ draws fr
local notation "Y₀" => unmarkGrid F hn menu Z
local notation "u₀" => unmarkAll F hn menu
local notation "st" => stain F ht hn menu P label value j₀ ref C₀ B N R q
local notation "mark" => register P (fun y => F.χ (u₀ y)) st test m B q n
local notation "ω" => Rules.record (Marking.rules mark event₀) draws
local notation "pal" => fun i : Γ₀ => Prod.snd (Prod.snd i)
local notation "color" => MRChecks.ArrayLaw.Shape.code (description (L := Λ₀) pal) ink
local notation "J₀" => view.K.erase view.z
local notation "O₀" => insert view.o (view.K.erase view.z)
local notation "b₀" => SampleFace.first view.K
local notation "b₁" => SampleFace.last (l := l)
local notation "K₁" => insert view.o view.K
local notation "c₂" => SampleFace.first K₁
local notation "c₃" => Function.update b₁ view.z (c₂ view.z)
local notation "z₀" => fun i => Z i (b₀ i)
local notation "x₀" => fun i => Z i (c₂ i)

variable {E : ByOption F}
theorem both_draw (hz : fr.z = view.z) (ho : fr.o = view.o)
    (eq : ∀ j a, E j (ChangeLattice.plain F hn menu j (Z j a)) = (C₀ j (Z j a)).D)
    (rule : LabelRule P label value m)
    (clean : ∀ x ∉ s.S, Ambient.Good A p x.resPrime)
    (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (limited : ∀ z, event₀ z → Ambient.limited A p t (m+1) B R (F.χ (u₀ z)))
    (tag : ink.2.1.1 = some w) (shade : ink.2.2 view.z = d.c)
    (painted : ω ∈ Marked.painted fr color)
    (prec : l ≤ N) (large : 2 < #view.K) :
    Nonempty (Tables F P d view.z ht E Y₀ b₀ b₁ J₀ N) ∧
    Nonempty (Tables F P d view.z ht E Y₀ c₂ c₃ O₀ N) ∧
    QACorner.Rows.Colors F Y₀ b₀ b₁ view.z J₀ ∧
    ∀ side, selected F (P w side) side (offset (P w) q d.c side) B E N q
      (F.corner Y₀ b₀) view.z := by
  have h := Ink.shifted mark event₀ draws pal ink fr painted
  have e := Ink.held mark event₀ draws pal ink fr painted
  rw [ho,hz] at e
  have hl := tag_of_ink F P ht hn menu label value j₀ ref C₀ Z ink tag h.1.2
  have hm := tag_of_ink F P ht hn menu label value j₀ ref C₀ Z ink tag e.1.2
  obtain ⟨x,y,cl⟩ := two_tables (u := b₀) (v := b₁) F P d ht hn menu label value j₀ ref
    C₀ Z eq view c₂ rule clean ok apart (limited _ h.1.1) hl hm h.2 e.2 prec large
  have hc : (st z₀).2.2 view.z = d.c :=
    (congrArg (fun i : ChangeLattice.Ink A p m t l N R q I => i.2.2 view.z) h.1.2).trans shade
  exact ⟨x,y,cl,shade_at F P d ht hn menu label value j₀ ref C₀ Z eq hl view.z hc⟩

end QAProbe.Ledger
#print axioms QAProbe.Ledger.both_draw
