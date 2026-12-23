import MRField.Release.QAProbeWindowProject
import MRField.Release.QAProbeLedgerValues

/-! The corresponding replacement check uses exactly the two scored
depth estimates of Window.selected_failure. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000
namespace QAProbe.Window
open MRField MRField.Sampling MRField.Sampling.Series MRField.Sampling.Series.Window
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Sites MRField.Euler MRField.Primes.Cells
open QAProbe.Native
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m t d l cap colors q n r R : ℕ} [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {A : Type} {c : Atom (Arch.number k) (p^(m+1)) → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {V : SAV.AbVar k}


open Arrays ChangeLattice QAInterp
attribute [local instance 5000] pieceAdd pieceModule
variable (W : Window s c (fun χ => atLayer V p t (m+1) χ ∧ Ambient.limited V p t (m+1) B R χ)
    (Change.obstacles V p t (m+1)) a b J ε p d (shadeCount V p q) l cap)
    (he : 0 < ε) (hn : 1 < p^(m+1))
    (ht : t ≤ m)
    {I : Type} (P : I → Bool → QADuality.Piece V p t)
    (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → QAInterp.Trace V p t)

open QAProbe QAProbe.Record MRChecks.Layout MRChecks.Tags MRField.FinitePair
variable (build : ∀ w (a : trials P W.count q r B w), a.Test p)
    [Fintype (TrialIndex P W.count q r B)]

open MRChecks.ReadStep MRChecks.Patterns MRChecks.Predicate MeasureTheory
open scoped MeasureTheory
variable [Fintype (Ink V p m t W.count n R q I)] [Fintype (Alphabet P q r)]
    {q₀ : Vertex (Fin W.count)} {K₀ : Finset (Fin W.count)}
    {θ : ProbabilityMeasure (Records W.count (Ink V p m t W.count n R q I) (Alphabet P q r))}
    {A' : MRChecks.Tags.Action (tests _ _)
      (θ : Measure (Records W.count (Ink V p m t W.count n R q I) (Alphabet P q r)))}
    {E' : MRChecks.Predicate.Family (Fin W.count)
      (Records W.count (Ink V p m t W.count n R q I) (Alphabet P q r))}
    {cut : MRChecks.Patterns.Cut A' q₀ E'} (fr : Frame cut.aux q₀ K₀)
    (y : TrialIndex P W.count q r B)
local notation "M₀" => W.catalogueAt (catalogue W P build)
local notation "X₀" => run W he hn ht P label value build n
local notation "ε₀" => half_pos (half_pos he)
local notation "X" => W.series he hn (choices W P build)
theorem replaced
    (left : MRChecks.Scored.depth (modules P W.count q r y.1).left y.2.1.T)
    (right : MRChecks.Scored.depth (modules P W.count q r y.1).right y.2.1.T)
    (u : Vertex (Fin W.count)) (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u)) :
    letI := finite_V P build y
    letI := finite_W P build y
    W.family.ReplacedAt ε₀ hn M₀ (W.codeFor P build y) X₀ fr u := by
  letI := finite_V P build y
  letI := finite_W P build y
  intro a₀ v Z j act names v₀ v₁ ok b₀ hb
  exact Ledger.at_test (W.atPanel a₀) P y.2.1 (build y.1 y.2.1) fr y.2.2 u j names v₀ v₁ hn
    (M₀ a₀) (X₀ a₀).paint (X₀ a₀).test ((X).event a₀) v (W.codeFor P build y) Z hu
    (polls W he hn ht P label value build n a₀ y) ok act left right b₀ hb

end QAProbe.Window
#print axioms QAProbe.Window.replaced
