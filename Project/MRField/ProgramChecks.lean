import MRField.WindowReal
import MRField.Release.QAProbeWindowReplace
import MRField.TrialPoints

/-! # Projection and replacement for every draw of the installed candidate program -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 16700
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


local notation "e₀" => half_pos (half_pos he)
local notation "M₀" => W.catalogueAt (QAProbe.Window.catalogue W P build)
local notation "pins" => QAProbe.Window.pointers W hn ht P build
local notation "question₀" => QAProbe.Window.questions W he hn P build (QAProbe.Window.cards W P build)
local notation "polls₀" => W.polling he hn P build (QAProbe.Window.catalogue W P build) question₀

variable (t₀ : W.Blocked he hn (QAProbe.Window.choices W P build)
    (QAProbe.Window.run W he hn ht P label value build n) (fun ink => ink.2.2) z₀)
    (w : I) (cand : trials P W.count q r B w) (v : cand.View)
    (fr : Frame t₀.cut.aux z₀ v.K)
    (left : depth (modules P W.count q r w).left cand.T)
    (right : depth (modules P W.count q r w).right cand.T)

local notation "y₀" => (Sigma.mk w (Sigma.mk cand v) : TrialIndex P W.count q r B)
local notation "test₀" => build w cand
local notation "code₀" => W.codeFor P build y₀
local notation "cards₀" => QAProbe.Window.cards W P build y₀

include left right in
theorem all_checks :
    letI := finite_V P build y₀
    letI := finite_W P build y₀
    (∀ u, W.family.ProjectedAt e₀ hn M₀ code₀ prog fr u) ∧
    (∀ u, Disjoint (keep fr) (MRChecks.Predicate.tags u) →
      W.family.ReplacedAt e₀ hn M₀ code₀ prog fr u) := by
  letI := finite_V P build y₀
  letI := finite_W P build y₀
  exact ⟨QAProbe.Window.projected W he hn ht P label value build fr y₀,
    QAProbe.Window.replaced W he hn ht P label value build fr y₀ left right⟩

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.all_checks
