import MRField.Release.QAProbeNarrowRule
import MRField.RecordTrial

/-! Simultaneous installation on the host's actual obstruction
window. The finite index, the two alphabets, the program and the
numbering are exactly the ones used by missing_on_run. -/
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
    (cards : ∀ i : TrialIndex P W.count q r B, Native.Trial (t := t) (A := V)
      W.family (fun _ h => h.1.1.1) (plans P build i))

def requests (d₀ : ℕ) (i : TrialIndex P W.count q r B) : Catalogue L := by
  letI := finite_V P build i
  letI := finite_W P build i
  exact (cards i).request d₀

local notation "req" => requests W P build cards
local notation "ε₀" => half_pos (half_pos he)
local notation "M₀" => W.catalogueAt req
local notation "X₀" => W.series he hn (W.menuAt req)

def questions (d₀ : ℕ) (i : TrialIndex P W.count q r B) :
    Question (plans P build i) → QAProbe.Record.Triple ((X₀).X d₀) → Prop :=
  (cards i).ask ε₀ hn M₀ d₀

theorem marked : Nonempty (W.MarkChoices hn (W.menuAt req) ht) :=
  W.choices_exist hn _ ht (W.menuAt_onto req)

variable (marks : W.MarkChoices hn (W.menuAt (requests W P build cards)) ht)

abbrev program (n : ℕ) :=
  W.samplingProgram he hn ht P label value build req
    (questions W he hn P build cards) marks n

theorem installed (n : ℕ) (i : TrialIndex P W.count q r B) :
    letI := finite_V P build i
    letI := finite_W P build i
    (cards i).installed ε₀ hn M₀ (W.codeFor P build i)
      (program W he hn ht P label value build cards marks n) := by
  letI := finite_V P build i
  letI := finite_W P build i
  exact Eventually.of_forall fun d₀ =>
    ⟨W.catalogueAt_includes req d₀ (cards i).z i,W.stored_at he hn ht P label value build req
      (questions W he hn P build cards) marks n d₀ i⟩

end QAProbe.Window
#print axioms QAProbe.Window.requests
#print axioms QAProbe.Window.questions
#print axioms QAProbe.Window.marked
#print axioms QAProbe.Window.installed
