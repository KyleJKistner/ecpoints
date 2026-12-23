import MRField.Release.QAProbeLedgerRows
import MRField.Release.QAProbeLedgerDraw
import MRField.Release.QAProbeLedgerClean
import MRField.KeepPaint

/-! The selected failure record gives all the common data of a
separated three-option draw. No upper coordinate at z is needed. -/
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

variable {M N R : ℕ} (ht : t ≤ m) (hn : 1 < p^(m+1)) (M₀ : Fin l → Catalogue K)
    (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → Trace A p t)
    (j₀ : Fin l) (ref : F.Vertex) (C₀ : Pointers F ht hn (fun i => Catalogue.marks F (M₀ i)))
open MRChecks.Relabel MRField.Arrays QAProbe.Record QAProbe.ReadingPlan
open MRChecks.Tags MRChecks.ReadStep MRChecks.Predicate MRChecks.Patterns MeasureTheory
open scoped MeasureTheory

local notation "menu" => fun i => Catalogue.marks F (M₀ i)
local notation "Γ₀" => ChangeLattice.Ink A p m t l N R q I
local notation "Λ₀" => Alphabet P q n
local notation "X₀" => decorated F hn M₀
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
    (test : ℕ → List (Sigma (decorated F hn M₀)) → Bool)
    (event₀ : (∀ i, decorated F hn M₀ i) → Prop)
    (draws : Options (decorated F hn M₀))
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


local notation "cols" => Slot.columns W₀ fr u F hn M₀ draws

variable {E : ByOption F}
theorem selection
    (eq : ∀ j a, E j (ChangeLattice.plain F hn menu j (Z j a)) = (C₀ j (Z j a)).D)
    (odd : Odd p) (clean : ∀ x ∉ s.S, Ambient.Good A p x.resPrime)
    (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (depth : Depth P d) (prec : l+q ≤ N)
    (tag : ink.2.1.1 = some w) (shade : ink.2.2 view.z = d.c)
    (norm : ∃ y b, MRChecks.Indexing.normal view.split y b ∧
      ink.2.2 view.z = ink.2.2 y ∧ ink.2.2 view.z = ink.2.2 b)
    (painted : ω ∈ Slot.tinted W₀ fr color u) :
    Triple F P d T view ht N E Y₀ first cols := by
  have h := Ink.slot_low mark event₀ draws pal ink fr W₀ painted
  have anchor := Slot.anchor W₀ fr u F hn M₀ draws
  refine ⟨odd,clean_reserve clean,ok,apart,Slot.separated W₀ fr u F hn M₀ draws apart,
    Slot.listed_at W₀ fr u F hn M₀ draws,anchor,prec,depth,?_⟩
  intro i hi
  have sel := ends_selected F P d ht hn menu label value j₀ ref C₀ Z eq view ink tag shade
    norm h.2 i hi
  have good : Normal F P d E N (F.corner Y₀ first) i := ⟨sel false,sel true⟩
  exact (congrArg (fun z => Normal F P d E N z i) anchor).mp good

end QAProbe.Ledger
#print axioms QAProbe.Ledger.selection
