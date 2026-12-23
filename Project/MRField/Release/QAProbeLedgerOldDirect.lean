import MRField.Release.QAProbeLedgerSeen
import MRField.Release.QAProbeLedgerTarget

/-! The complete old-sheet test for any separated three-option
draw of the host's selected candidate with its actual paired test. -/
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
variable [Algebra k ℂ] (Cᵥ : ConstituentsAt A p t) {q n B : ℕ} (w : Cᵥ.I)
    (d : trials Cᵥ.pieces l q n B w)
local notation "P" => Cᵥ.pieces
local notation "T" => Cᵥ.test w d
variable {M N R : ℕ} (ht : t ≤ m) (hn : 1 < p^(m+1)) (M₀ : Fin l → Catalogue K)
    (label : Character k → Option Cᵥ.I) (value : Character k → Bool → SAV.GK k → Trace A p t)
    (j₀ : Fin l) (ref : F.Vertex) (C₀ : Pointers F ht hn (fun i => Catalogue.marks F (M₀ i)))
open MRChecks.Relabel MRField.Arrays QAProbe.Record QAProbe.ReadingPlan
open MRChecks.Tags MRChecks.ReadStep MRChecks.Predicate MRChecks.Patterns MeasureTheory
open scoped MeasureTheory

local notation "menu" => fun i => Catalogue.marks F (M₀ i)
local notation "Γ₀" => ChangeLattice.Ink A p m t l N R q Cᵥ.I
local notation "Λ₀" => Alphabet Cᵥ.pieces q n
local notation "X₀" => decorated F hn M₀
variable (view : d.View)
local notation "W₀" => view.plan T
variable
    [Fintype (ChangeLattice.Ink A p m t l N R q Cᵥ.I)] [Fintype (Alphabet Cᵥ.pieces q n)]
    {q₀ u : MRChecks.Tags.Vertex (Fin l)} {I₀ : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l (ChangeLattice.Ink A p m t l N R q Cᵥ.I) (Alphabet Cᵥ.pieces q n))}
    {A' : MRChecks.Tags.Action (tests _ _)
      (θ : Measure (Records l (ChangeLattice.Ink A p m t l N R q Cᵥ.I) (Alphabet Cᵥ.pieces q n)))}
    {E' : MRChecks.Predicate.Family (Fin l) (Records l (ChangeLattice.Ink A p m t l N R q Cᵥ.I) (Alphabet Cᵥ.pieces q n))}
    {cut : MRChecks.Patterns.Cut A' q₀ E'} (fr : Frame cut.aux q₀ I₀)
    (ink : ChangeLattice.Ink A p m t l N R q Cᵥ.I)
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


local notation "D" => design F P d T view
local notation "S" => Slot.upperIndex W₀ fr
local notation "δ" => Slot.switches W₀

theorem old_report (hz : fr.z = view.z) (ho : fr.o = view.o)
    (rule : LabelRule P label value m)
    (odd : Odd p) (reserve : ReservedLayer A s q)
    (left : (Cᵥ.proj w).l + (n+1) ≤ q)
    (right : (Cᵥ.proj w).l + Cᵥ.dualCost n w ≤ 2*q)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (limited : ∀ z, event₀ z → Ambient.limited A p t (m+1) B R (F.χ (u₀ z)))
    (depth : Depth P d) (prec : l+q ≤ N) (large : 2 < #view.K)
    (tag : ink.2.1.1 = some w) (table : d.T = seen (flags l Γ₀ Λ₀) cut)
    (shade : ink.2.2 view.z = d.c)
    (norm : ∃ y b, MRChecks.Indexing.normal view.split y b ∧
      ink.2.2 view.z = ink.2.2 y ∧ ink.2.2 view.z = ink.2.2 b)
    (known : ω ∈ Slot.known W₀ fr u)
    (painted : ω ∈ Slot.tinted W₀ fr color u)
    (code : Question W₀ ↪ ℕ)
    (stored : Stores code ((D).poll hn M₀ (admissible F P d T view)) mark) :
    Slot.read fr code u ω = some ((D).span cols) := by
  apply read_report F P d T ht hn M₀ label value j₀ ref C₀ view fr test event₀ draws code stored
  exact feasible F P d T ht hn M₀ label value j₀ ref C₀ view fr ink test event₀ draws
    hz ho rule odd reserve.clean apart limited depth prec large tag table shade norm known painted
    (Direct.lifts Cᵥ w d) (Direct.form Cᵥ w d view ht)
    (Direct.actions F Cᵥ w d view ht Y₀ first)
    (fun _ _ v change cl z =>
      Direct.retained F Cᵥ w d view ht Y₀ first v z reserve left right apart change cl)

end QAProbe.Ledger
#print axioms QAProbe.Ledger.old_report
