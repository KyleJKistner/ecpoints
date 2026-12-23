import MRField.ProgramValid
import MRField.Release.QAProbeWindowSample

/-! # Vanishing of the phase for the sampled pair in an exposed layer -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 15500
namespace MRField.Sampling.Series.Window
open QAProbe.Window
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
variable (stage : W.Blocked he hn (QAProbe.Window.choices W C.pieces (C.test (r := Z.r)))
      (QAProbe.Window.run W he hn ht C.pieces (C.label m) (C.value m) (C.test (r := Z.r)) n)
      (fun ink => ink.2.2) q₀)
    (w : C.I) (cand : trials C.pieces W.count Z.q Z.r B w) (v : cand.View)
    (fr : Frame stage.cut.aux q₀ v.K)
theorem actual_sample (odd : 2 < p) (reserve : ReservedLayer V s Z.q)
    (prec : W.count+Z.q ≤ n) (chosen : stage.i.2.1.1 = some w)
    (left : depth (modules P W.count Z.q Z.r w).left cand.T)
    (right : depth (modules P W.count Z.q Z.r w).right cand.T)
    (ex : Exposed stage (modules P W.count Z.q Z.r w) (fun g => (P w false).representation g)
      (fun g => (P w true).representation g) (test w) cand v)
    (hz : fr.z = v.z) (ho : fr.o = v.o)
    (space : 2*Z.q ≤ l) :
    W.SampleValid he hn ht P (C.label m) (C.value m) test q₀ stage w cand v fr := by
  intro d₀ nz draw apart ok painted hit
  exact QAProbe.Window.sample_at C Z W he hn ht q₀ stage w cand v fr
    odd reserve prec chosen left right ex hz ho space d₀ nz draw apart ok painted hit

end MRField.Sampling.Series.Window
#print axioms MRField.Sampling.Series.Window.actual_sample
