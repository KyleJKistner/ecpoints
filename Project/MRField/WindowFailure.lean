import MRField.WindowBoxes
import MRField.DefeatedView

/-! # A failed test for the selected active constituent on an actual marked sample -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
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
    (menu : ℕ → Fin W.count → Menu L (p^(m+1))) (ht : t ≤ m)
    {I : Type} (P : I → Bool → QADuality.Piece V p t)
    (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → QAInterp.Trace V p t)

local notation "X" => W.series he hn menu
local notation "G₀" => Fin W.count
local notation "Φ" => Ink V p m t W.count n R q I
local notation "L₀" => Alphabet P q r
local notation "π" => Coeff.pi p t

variable (marks : W.MarkChoices hn menu ht)
    (test : ∀ d₀, ℕ → List (Sigma ((W.series he hn menu).X d₀)) → Bool)
local notation "r₀" => W.combined he hn menu ht P label value marks test n r
open MRChecks.Scored Finset

open MRChecks.Relabel MRChecks.Tags MRChecks.Patterns MRChecks.Blocks
open MRChecks.Twin FinitePair
variable [Fintype (Ink V p m t W.count n R q I)] [Fintype (Alphabet P q r)]
    (z₀ : Vertex (Fin W.count))
local notation "pal" => (fun ink : Φ => Prod.snd (Prod.snd ink))

abbrev trials (l q r B : ℕ) (w : I) :=
  Candidate (fun g => (P w false).representation g)
    (fun g => (P w true).representation g) (modules P l q r w) (B+1)

variable (stage : W.Blocked he hn menu
    (W.combined he hn menu ht P label value marks test n r)
    (fun ink => ink.2.2) z₀)
    (build : ∀ w (a : trials P W.count q r B w), a.Test p)

theorem selected_failure
    (clean : ∀ v ∉ s.S, Ambient.Good V p v.resPrime)
    (rule : LabelRule P label value m)
    (prec : W.count ≤ n)
    (hcap : ChangeLattice.cap V p q r ≤ cap)
    (orbit : ∀ w b, Initial.enough π r (B+2) (fun g => (P w b).representation g)) :
    ∃ (w : I) (cand : trials P W.count q r B w) (v : cand.View),
      stage.i.2.1.1 = some w ∧
      depth (modules P W.count q r w).left cand.T ∧
      depth (modules P W.count q r w).right cand.T ∧
      Exposed stage (modules P W.count q r w) (fun g => (P w false).representation g)
        (fun g => (P w true).representation g) (build w) cand v ∧
      Rejects stage (modules P W.count q r w) (fun g => (P w false).representation g)
        (fun g => (P w true).representation g) cand v := by
  let χ := W.signedField he hn menu stage.a₀ stage.z
  have event : atLayer V p t (m+1) χ :=
    (W.at_event he hn menu stage.a₀ stage.z stage.event).2.1
  obtain ⟨w,hw⟩ := rule.present χ event
  have tag : stage.i.2.1.1 = some w :=
    (congrArg (fun a : Φ => a.2.1.1) stage.label.symm).trans hw
  have valid := W.local_depth (n := n) (r := r) he hn menu ht P label value marks test
    stage.a₀ stage.z rule hw (orbit w)
  let D := modules P W.count q r w
  obtain ⟨_,_,prop⟩ := point_depth (P w true) true (rule.active χ w hw true) B
  obtain ⟨g,hg⟩ := (prop 0).2
  have live : ∃ y, y ∉ MRChecks.Power.multiples π (B+1+1) (P w true).lattice :=
    ⟨_,hg⟩
  obtain ⟨a,v,hv,fail⟩ := stage.defeated D
    (fun g => (P w false).representation g) (fun g => (P w true).representation g) (build w)
    ((ChangeLattice.bound P W.count q r w).trans hcap) valid live
    (W.cover_at he hn menu ht P label value marks test stage.a₀ clean rule prec stage.i tag _ stage.boxes)
  refine ⟨w,a,v,tag,?_,?_,hv,fail⟩
  · rw [hv.1]
    exact Initial.one D.left _ stage.seen₀ valid.1
  · rw [hv.1]
    exact Initial.one D.right _ stage.seen₀ valid.2

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.selected_failure
