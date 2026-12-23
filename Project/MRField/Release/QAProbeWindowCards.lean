import MRField.Release.QAProbeWindowInstall
import MRField.Release.QAProbeLedgerBook

/-! Install all candidates at once. The registers, admissibility
guards and catalogue are built from the candidate reductions. -/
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

def cards (y : TrialIndex P W.count q r B) :
    Native.Trial (t := t) (A := V) W.family (fun _ h => h.1.1.1) (plans P build y) where
  z := y.2.2.z
  o := y.2.2.o
  sheet a₀ := Ledger.design (W.atPanel a₀) P y.2.1 (build y.1 y.2.1) y.2.2
  hz _ := rfl
  ho _ := rfl
  guard a₀ := Ledger.admissible (W.atPanel a₀) P y.2.1 (build y.1 y.2.1) y.2.2

abbrev catalogue := requests W P build (cards W P build)
abbrev choices := W.menuAt (catalogue W P build)

def pointers : W.MarkChoices hn (choices W P build) ht :=
  Classical.choice (marked W hn ht P build (cards W P build))

abbrev run (n : ℕ) :=
  program W he hn ht P label value build (cards W P build) (pointers W hn ht P build) n

local notation "M₀" => W.catalogueAt (catalogue W P build)
local notation "X₀" => run W he hn ht P label value build
local notation "ε₀" => half_pos (half_pos he)

theorem ready (n : ℕ) (y : TrialIndex P W.count q r B) :
    letI := finite_V P build y
    letI := finite_W P build y
    (cards W P build y).installed ε₀ hn M₀ (W.codeFor P build y) (X₀ n) :=
  installed W he hn ht P label value build (cards W P build) (pointers W hn ht P build) n y

theorem polls (n a₀ : ℕ) (y : TrialIndex P W.count q r B) :
    Stores (W.codeFor P build y) ((cards W P build y).ask ε₀ hn M₀ a₀) (X₀ n a₀) :=
  W.stored_at he hn ht P label value build (catalogue W P build)
    (questions W he hn P build (cards W P build)) (pointers W hn ht P build) n a₀ y

end QAProbe.Window
#print axioms QAProbe.Window.cards
#print axioms QAProbe.Window.catalogue
#print axioms QAProbe.Window.pointers
#print axioms QAProbe.Window.run
#print axioms QAProbe.Window.ready
#print axioms QAProbe.Window.polls
