import MRField.Release.QAProbeWindowCards
import MRField.Release.QAProbeLedgerOldDirect
import MRField.WindowFailure

/-! The old reading test at a single actual stage of Window.run.
Only hypotheses of the fixed layer and its exposed record remain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15500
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

open QAProbe QAProbe.Record MRChecks.Layout MRChecks.Tags MRField.FinitePair
open MRChecks.ReadStep MRChecks.Patterns MRChecks.Predicate MeasureTheory MRChecks.Scored
open scoped MeasureTheory
variable [Algebra k ℂ] (C : ConstituentsAt V p t) (Z : C.Precision B)
    (W : Window s c (fun χ => atLayer V p t (m+1) χ ∧ Ambient.limited V p t (m+1) B R χ)
      (Change.obstacles V p t (m+1)) a b J ε p d (shadeCount V p Z.q) l cap)
    (he : 0 < ε) (hn : 1 < p^(m+1)) (ht : t ≤ m)
    [Fintype (TrialIndex C.pieces W.count Z.q Z.r B)]
    [Fintype (Ink V p m t W.count n R Z.q C.I)] [Fintype (Alphabet C.pieces Z.q Z.r)]
    (q₀ : Vertex (Fin W.count))
local notation "P" => C.pieces
local notation "test" => C.test (l := W.count) (q := Z.q) (r := Z.r) (B := B)
local notation "reg" => run W he hn ht P (C.label m) (C.value m) test n
local notation "M₀" => W.catalogueAt (catalogue W P test)
local notation "menu" => choices W P test
local notation "e₀" => half_pos (half_pos he)
local notation "pal" => (fun i : Ink V p m t W.count n R Z.q C.I => Prod.snd (Prod.snd i))
local notation "desc" => description (L := Alphabet P Z.q Z.r) pal

variable (stage : W.Blocked he hn (choices W C.pieces (C.test (r := Z.r)))
      (run W he hn ht C.pieces (C.label m) (C.value m) (C.test (r := Z.r)) n)
      (fun ink => ink.2.2) q₀)
    (w : C.I) (cand : trials C.pieces W.count Z.q Z.r B w) (v : cand.View)
    (fr : Frame stage.cut.aux q₀ v.K)
local notation "idx" => (Sigma.mk w (Sigma.mk cand v) : TrialIndex P W.count Z.q Z.r B)
local notation "code" => W.codeFor P test idx
local notation "ink₀" => MRChecks.ArrayLaw.Shape.code desc stage.i
local notation "U₀" => plans P test idx
local notation "X" => W.series he hn menu
local notation "obs" => Marked.observe W.family e₀ hn menu reg
local notation "pin" => pointers W hn ht P test

theorem old_at (odd : 2 < p) (reserve : ReservedLayer V s Z.q)
    (prec : W.count+Z.q ≤ n) (chosen : stage.i.2.1.1 = some w)
    (left : depth (modules P W.count Z.q Z.r w).left cand.T)
    (right : depth (modules P W.count Z.q Z.r w).right cand.T)
    (ex : Exposed stage (modules P W.count Z.q Z.r w) (fun g => (P w false).representation g)
      (fun g => (P w true).representation g) (test w) cand v)
    (hz : fr.z = v.z) (ho : fr.o = v.o)
    (u : Vertex (Fin W.count)) (d₀ : ℕ) (draw : Options ((X).X d₀))
    (apart : Marked.apart W.family e₀ hn menu (Slot.indices fr u) d₀ draw)
    (ok : obs d₀ draw ∈ Slot.known U₀ fr u)
    (colored : obs d₀ draw ∈ Slot.tinted U₀ fr ink₀ u) :
    Slot.read fr code u (obs d₀ draw) ≠ none := by
  have large : 2 < v.K.card := lt_of_lt_of_le (by omega : 2 < W.u+l+4) ex.2.2.1
  have hit := Ledger.old_report (W.atPanel d₀) C w cand ht hn (M₀ d₀) (C.label m) (C.value m)
    ⟨0,W.count_pos⟩ (W.basePoint he d₀) (pin d₀) v fr stage.i (reg d₀).test
    ((X).event d₀) draw hz ho (C.rule m) (hp.out.odd_of_ne_two (by omega))
    reserve (Z.left_room w) (Z.right_room w) apart
    (fun z h => (W.at_event he hn menu d₀ z h).2.2.1) ⟨left,right,Z.initial⟩
    prec large chosen ex.1 ex.2.1 ex.2.2.2.1 ok colored code
    (polls W he hn ht P (C.label m) (C.value m) test n d₀ idx)
  exact fun bad => Option.some_ne_none _ (hit.symm.trans bad)

end QAProbe.Window
#print axioms QAProbe.Window.old_at
