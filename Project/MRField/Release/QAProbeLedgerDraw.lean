import MRField.Release.QAProbeLedgerProper
import MRField.Release.QAProbeLedgerShade
import MRField.Release.QAProbeLedgerSlot
import MRField.Release.QAProbeSlotMatrix

/-! From the actual marked draw and the exposed table to both
proper scaled tables and the one extra face for each old box. -/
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
    {cut : MRChecks.Patterns.Cut A' q₀ E'} (fr : Frame cut.aux q₀ I₀)
    (ink : ChangeLattice.Ink A p m t l N R q I)
    (test : ℕ → List (Sigma (Sample F hn menu)) → Bool)
    (event₀ : (∀ i, Sample F hn menu i) → Prop)
    (draws : Options (Sample F hn menu))
local notation "Z" => Ink.grid₃ draws fr u
local notation "Y₀" => unmarkGrid F hn menu Z
local notation "u₀" => unmarkAll F hn menu
local notation "st" => stain F ht hn menu P label value j₀ ref C₀ B N R q
local notation "mark" => register P (fun y => F.χ (u₀ y)) st test m B q n
local notation "ω" => Rules.record (Marking.rules mark event₀) draws
local notation "pal" => fun i : Γ₀ => Prod.snd (Prod.snd i)
local notation "color" => MRChecks.ArrayLaw.Shape.code (description (L := Λ₀) pal) ink
local notation "first" => Slot.lowerIndex W₀ fr
local notation "z₀" => fun i => Z i (first i)
local notation "K₀" => view.K.erase view.z

variable (b₀ : Boxes (view.plan T)) {E : ByOption F}
local notation "b₁" => Slot.switches W₀ b₀
local notation "last" => Slot.upperIndex W₀ fr b₁

theorem old_draw (hz : fr.z = view.z) (ho : fr.o = view.o)
    (eq : ∀ j a, E j (ChangeLattice.plain F hn menu j (Z j a)) = (C₀ j (Z j a)).D)
    (rule : LabelRule P label value m)
    (clean : ∀ x ∉ s.S, Ambient.Good A p x.resPrime)
    (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (limited : ∀ z, event₀ z → Ambient.limited A p t (m+1) B R (F.χ (u₀ z)))
    (tag : ink.2.1.1 = some w)
    (table : d.T = seen (flags l Γ₀ Λ₀) cut)
    (known : ω ∈ Slot.known W₀ fr u)
    (painted : ω ∈ Slot.painted W₀ fr color u)
    (prec : l ≤ N) :
    (∃ Z' : Tables F P d view.z ht E Y₀ first last K₀ N,
      ∀ H ⊂ insert view.z K₀, Z'.Inside H) ∧
    Extra F P d T view (F.corner Y₀ first) (F.corner Y₀ last) := by
  have z := Ink.slot_low mark event₀ draws pal ink fr W₀ painted
  have label₀ := tag_of_ink F P ht hn menu label value j₀ ref C₀ Z ink tag z.2
  refine enlarged F P d T ht hn menu label value j₀ ref C₀ Z eq test rule clean ok apart view
    (limited _ z.1) label₀ ?_ ?_ ?_ prec
  · have out : fr.z ∉ (W₀).J := hz.symm ▸ view.z_out
    exact hz ▸ Slot.index_z W₀ fr b₁ out
  · intro H sub
    have ss : H ⊆ insert fr.o (W₀).J := ho.symm ▸ sub
    exact Ink.slot_same mark event₀ draws pal ink fr W₀ b₁ H painted (Slot.switches_sub W₀ b₀) ss
  intro H sub
  have ss : H ⊆ insert fr.o (W₀).J := ho.symm ▸ sub
  have e := Ink.slot_seen mark event₀ draws fr W₀ b₁ H known (Slot.switches_sub W₀ b₀) ss
  exact (congrArg (fun a => a H) table).symm ▸ e

end QAProbe.Ledger
#print axioms QAProbe.Ledger.old_draw
