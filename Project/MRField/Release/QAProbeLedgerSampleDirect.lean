import MRField.Release.QAProbeLedgerDouble
import MRField.Release.QAProbeLedgerPhase
import MRField.Release.QAProbeLedgerPrimes

/-! The scalar phase on the actual pair of sampled marked primes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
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
    {cut : MRChecks.Patterns.Cut A' q₀ E'} (fr : Frame cut.aux q₀ view.K)
    (ink : ChangeLattice.Ink A p m t l N R q Cᵥ.I)
    (test : ℕ → List (Sigma (decorated F hn M₀)) → Bool)
    (event₀ : (∀ i, decorated F hn M₀ i) → Prop)
    (draws : Options (decorated F hn M₀))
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


local notation "D" => design F P d T view
local notation "K₀" => insert view.z (view.K.erase view.z)
local notation "G₀" => matrixGrid F view.z ht Y₀
local notation "w₀" => Z view.z (b₀ view.z)
local notation "w₁" => Z view.z (b₁ view.z)

variable [Module.Finite (ZMod p) (view.plan (Cᵥ.test w d)).V]
    [Module.Finite (ZMod p) (view.plan (Cᵥ.test w d)).W]

theorem sample_phase (hz : fr.z = view.z) (ho : fr.o = view.o)
    (rule : LabelRule P label value m)
    (odd : 2 < p) (reserve : ReservedLayer A s q)
    (left : (Cᵥ.proj w).l + (n+1) ≤ q)
    (right : (Cᵥ.proj w).l + Cᵥ.dualCost n w ≤ 2*q)
    (pay : Cᵥ.dualCost n w + (n+1) + (B+1) ≤ q)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i))
    (limited : ∀ z, event₀ z → Ambient.limited A p t (m+1) B R (F.χ (u₀ z)))
    (depth : Depth P d) (prec : l+q ≤ N) (large : 2 < #view.K)
    (tag : ink.2.1.1 = some w) (shade : ink.2.2 view.z = d.c)
    (table : d.T = seen (flags l Γ₀ Λ₀) cut)
    (good : ω ∈ Marked.good fr) (painted : ω ∈ Marked.painted fr color)
    (code : Question W₀ ↪ ℕ)
    (stored : Stores code ((D).poll hn M₀ (admissible F P d T view)) mark)
    (inc : (M₀ view.z).Includes (D).singles) (hi : i ≠ 0) {bot top : ℕ}
    (gap : ∀ side, MRChecks.Windows.free
      (Change.excluded A (atVertex G₀ b₀ b₁ side K₀) (QACorner.Grid.lc G₀ b₀ b₁ side K₀)) bot top)
    (room : ∀ r ≤ 2*q, r+(1+(Finset.card J₀+1)) ≤ top ∧ bot+r+2 ≤ #J₀) :
    ω ∈ phase code (phaseTags (W₀).J view.z view.o q₀ fr.a) 0 := by
  obtain ⟨E,ok,eq⟩ := extend_marks F ht hn menu C₀ Z apart
  obtain ⟨⟨z⟩,extra,cl,norm⟩ := recorded_draw F P d T ht hn M₀ label value j₀ ref C₀
    view fr ink test event₀ draws hz ho eq rule reserve.clean ok apart limited tag shade table
    good painted (by omega : l ≤ N) large (Direct.lifts Cᵥ w d)
  obtain ⟨other⟩ := away_draw F P d T view fr hn M₀ draws apart extra
  have dist : QACorner.Rows.Distinct F Y₀ b₀ b₁ view.z J₀ :=
    distinct F Y₀ view.K (by rw [insert_erase view.hz]) apart
  refine phase_draw F P d T view fr hn M₀ mark event₀ draws code stored extra ?_
  exact Direct.primes F Cᵥ w d view ht Y₀ b₀ b₁ z w₀ w₁
    (C₀ view.z w₀).selection (C₀ view.z w₁).selection inc hi odd depth reserve left right pay
    ok dist cl prec norm other rfl rfl
    (point_at F ht E hn menu C₀ Z eq view.z (b₀ view.z))
    (point_at F ht E hn menu C₀ Z eq view.z (b₁ view.z)) gap room

end QAProbe.Ledger
#print axioms QAProbe.Ledger.sample_phase
