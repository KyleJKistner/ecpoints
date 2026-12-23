import MRField.Release.QAProbeLedgerSelection
import MRField.Release.QAProbeLedgerHeld

/-! Every old box of a separated trial. The existence of the
mark extension follows from separation, and the old readings are
independent of which extension is used. -/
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


local notation "D" => design F P d T view
local notation "S" => Slot.upperIndex W₀ fr
local notation "δ" => Slot.switches W₀

theorem feasible (hz : fr.z = view.z) (ho : fr.o = view.o)
    (rule : LabelRule P label value m)
    (odd : Odd p) (clean : ∀ x ∉ s.S, Ambient.Good A p x.resPrime)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (limited : ∀ z, event₀ z → Ambient.limited A p t (m+1) B R (F.χ (u₀ z)))
    (depth : Depth P d) (prec : l+q ≤ N) (large : 2 < #view.K)
    (tag : ink.2.1.1 = some w) (table : d.T = seen (flags l Γ₀ Λ₀) cut)
    (shade : ink.2.2 view.z = d.c)
    (norm : ∃ y b, MRChecks.Indexing.normal view.split y b ∧
      ink.2.2 view.z = ink.2.2 y ∧ ink.2.2 view.z = ink.2.2 b)
    (known : ω ∈ Slot.known W₀ fr u)
    (painted : ω ∈ Slot.tinted W₀ fr color u)
    (L : Lifts P d T) (f : (L.shape view ht).Form)
    (action : ∀ v, (L.shape view ht).Actions f F Y₀ first v)
    (loc : ∀ (E : ByOption F), NormalOptions F ht E →
      ∀ v, (∀ j ∈ K₀, first j ≠ v j) → QACorner.Rows.Colors F Y₀ first v view.z K₀ →
      ∀ z : L.Pair (E := E) (Y := Y₀) (u := first) (v := v) (N := N) view ht,
        z.Retained (action v)) :
    (D).possible cols ∧ admissible F P d T view cols := by
  obtain ⟨E,ok,eq⟩ := extend_marks F ht hn menu C₀ Z apart
  have H := selection F P d T ht hn M₀ label value j₀ ref C₀ view fr ink test event₀ draws eq
    odd clean ok apart depth prec tag shade norm painted
  refine H.feasible ?_
  intro b₀
  obtain ⟨⟨A₀,inside⟩,extra⟩ := old_draw F P d T ht hn menu label value j₀ ref C₀
    view fr ink test event₀ draws b₀ hz ho eq rule clean ok apart limited tag table known painted
    (by omega : l ≤ N)
  obtain ⟨z⟩ := L.paired view ht A₀ inside
  have clr := held_draw F P d T ht hn menu label value j₀ ref C₀
    view fr ink test event₀ draws b₀ hz large painted
  have ch : ∀ j ∈ K₀, first j ≠ S (δ b₀) j :=
    changes P d T view fr b₀
  have other : S (δ b₀) view.o ≠ first view.o :=
    ho ▸ Slot.index_o W₀ fr (δ b₀)
  exact ⟨⟨S (δ b₀),Slot.matched W₀ fr u F hn M₀ draws b₀,L,f,z,
    forward F P d T view _ _ extra (fun e => other (apart _ e)),
    action _,loc E ok _ ch clr z⟩⟩

end QAProbe.Ledger
#print axioms QAProbe.Ledger.feasible
