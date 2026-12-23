import MRField.Release.QAProbeWindowCards
import MRField.WindowSubmitted

/-! # A rejected step for the actual program containing all candidate tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 10500
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m t d l cap colors q n r R : ℕ} [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {A : Type} {c : Atom (Arch.number k) (p^(m+1)) → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {V : SAV.AbVar k}


namespace Series.Window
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

local notation "Φ" => Ink V p m t W.count n R q I
local notation "Γ₀" => TrialIndex P W.count q r B
local notation "π" => Coeff.pi p t
local notation "pal" => (fun ink : Φ => Prod.snd (Prod.snd ink))

open MRChecks.Scored MRChecks.ReadStep
variable [Fintype (Ink V p m t W.count n R q I)] [Fintype (Alphabet P q r)]
    (z₀ : Vertex (Fin W.count))
local notation "prog" => QAProbe.Window.run W he hn ht P label value build n
local notation "menu₀" => QAProbe.Window.choices W P build
local notation "requests₀" => QAProbe.Window.catalogue W P build
local notation "elems₀" => QAProbe.Window.cards W P build

theorem rejects_on_run (odd : 2 < p)
    (clean : ∀ v ∉ s.S, Ambient.Good V p v.resPrime)
    (rule : LabelRule P label value m)
    (prec : W.count ≤ n)
    (hcap : ChangeLattice.cap V p q r ≤ cap)
    (orbit : ∀ w b, Initial.enough π r (B+2) (fun g => (P w b).representation g)) :
    ∃ (stage : W.Blocked he hn menu₀ prog pal z₀)
      (w : I) (cand : trials P W.count q r B w) (v : cand.View),
      stage.i.2.1.1 = some w ∧
      depth (modules P W.count q r w).left cand.T ∧
      depth (modules P W.count q r w).right cand.T ∧
      Exposed stage (modules P W.count q r w) (fun g => (P w false).representation g)
        (fun g => (P w true).representation g) (build w) cand v ∧
      Rejects stage (modules P W.count q r w) (fun g => (P w false).representation g)
        (fun g => (P w true).representation g) cand v := by
  obtain ⟨stage⟩ := W.blocked_exists he hn menu₀ prog pal z₀ odd
  refine ⟨stage,?_⟩
  exact W.selected_failure (n := n) (r := r) he hn menu₀ ht P label value
    (QAProbe.Window.pointers W hn ht P build)
    (W.polling he hn P build requests₀ (QAProbe.Window.questions W he hn P build elems₀))
    z₀ stage build clean rule prec hcap orbit

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.rejects_on_run
